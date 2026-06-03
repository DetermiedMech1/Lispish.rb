# frozen_string_literal: false

Section  = Data.define(:body)
TailCall = Data.define(:fn, :args)

class Interpreter
  def initialize
    @env = build_stdlib
  end

  # ── Lexer ──

  def lex(source, pos = 0)
    tokens = []
    i      = pos

    until (char = source[i]).nil?
      case char
      when /\s/ # skip

      when /\d/
        char << source[i += 1] while source[i + 1]&.match?(/\d|\./)
        tokens << char.to_f

      when '-'
        if source[i + 1]&.match?(/\d/)
          char << source[i += 1] while source[i + 1]&.match?(/\d|\./)
          tokens << char.to_f
        else
          char << source[i += 1] until source[i + 1]&.match?(/[\s()\[\]]/)
          tokens << char.to_sym
        end

      when '"'
        i += 1
        str = +''
        until source[i] == '"' || source[i].nil?
          str << source[i]
          i += 1
        end
        tokens << str

      when '(' then tokens << (_, i = lex(source, i + 1))[0]
      when ')' then return [tokens, i]
      when '{' then body, i = lex(source, i + 1)
                    tokens << Section.new(body: body)
      when '}' then return [tokens, i]

      else
        char << source[i += 1] until source[i + 1]&.match?(/[\s()\[\]]/)
        tokens << char.to_sym
      end

      i += 1
    end

    [tokens, i]
  end

  # ── Interpreter ──

  def interpret(expr, locals = {})
    return nil                                                    if expr.nil?
    return resolve(expr, locals)                                  if expr.is_a?(Symbol)
    return expr                                                   if expr.is_a?(String)
    return expr                                                   if expr.is_a?(Section)
    return expr                                                   if expr.is_a?(Array) && expr.empty?
    return expr                                                   unless expr.is_a?(Array)
    return evaluate_if(expr, locals)                              if expr[0] == :if
    return interpret_block(expr, locals)                          if expr[0] == :block
    return evaluate_import(expr)                                  if expr[0] == :import
    return { params: expr[1], body: expr[2], closure: locals }    if expr[0] == :lambda
    return evaluate_set(expr, locals) if expr[0] == :set
    return evaluate_with(expr, locals) if expr[0] == :with

    if expr[0] == :recur
      return TailCall.new(fn: locals[:__fn__],
                          args: expr[1..].map { |a| interpret(a, locals) })
    end

    head, *tail = expr
    call([interpret(head, locals), *tail.map { |node| interpret(node, locals) }])
  end

  def run(exprs)
    exprs.each { |expr| interpret(expr) }
  end

  attr_reader :env

  private

  # ── Resolution ──

  def resolve(symbol, locals)
    return symbol         if placeholder?(symbol)
    return locals[symbol] if locals.key?(symbol)
    return @env[symbol]   if @env.key?(symbol)

    symbol
  end

  # ── Dispatch ──

  def call(expr)
    fn, *args = expr
    case fn
    when Proc    then call_proc(fn, args)
    when Hash    then call_lambda(fn, args)
    when Section then call_section(fn, args)
    else              fn
    end
  end

  def call_proc(fn, args)
    raise ArgumentError, 'wrong number of arguments' unless fn.arity == args.length || fn.arity == -1

    fn.call(*args)
  end

  def call_lambda(fn, args)
    result = interpret(fn[:body], build_locals(fn, args))
    result = interpret(result.fn[:body], build_locals(result.fn, result.args)) while result.is_a?(TailCall)
    result
  end

  def call_section(fn, args)
    interpret(fn.body.map { |node| placeholder?(node) ? args[node.to_s[1..].to_i - 1] : node })
  end

  # ── Special forms ──

  def evaluate_if(expr, locals)
    _, condition, then_branch, else_branch = expr
    interpret(interpret(condition, locals) ? then_branch : else_branch, locals)
  end

  def interpret_block(expr, locals)
    expr[1..].reduce(nil) { |_, e| interpret(e, locals) }
  end

  def evaluate_import(expr)
    exprs, = lex(File.read("#{expr[1].to_s.tr(':', '/')}.lsp"))
    exprs.each { |e| interpret(e) }
  end

  def evaluate_set(expr, locals)
    _, name, val = expr
    @env[name] = interpret(val, locals)
  end

  def evaluate_with(expr, locals)
    _, name, val, body = expr
    new_locals = locals.merge(name => interpret(val, locals))
    interpret(body, new_locals)
  end

  # ── Helpers ──

  def build_locals(fn, args)
    locals = fn[:closure].dup.merge(__fn__: fn)
    params = fn[:params]

    if (rest_idx = params.index { |p| p.to_s.start_with?('*') })
      params[...rest_idx].each_with_index { |p, i| locals[p] = args[i] }
      locals[params[rest_idx].to_s[1..].to_sym] = args[rest_idx..]
    else
      params.each_with_index { |p, i| locals[p] = args[i] }
    end

    locals
  end

  def placeholder?(node)
    node.is_a?(Symbol) && node.to_s.start_with?('!')
  end

  # ── Standard library --
  def build_stdlib
    comparisons = %i[== != < > <= >=].to_h do |op|
      [op, ->(a, b) { a.public_send(op, b) }]
    end

    {
      t: true,
      f: false,

      '+':  ->(*args) { args.inject :+ },
      '-':  ->(*args) { args.inject :- },
      '*':  ->(*args) { args.inject :* },
      '/':  ->(*args) { args.inject :/ },
      '//': ->(*args) { args.inject(:/).floor },
      mean: ->(*args) { args.empty? ? 0 : args.sum / args.length },

      **comparisons,

      not:  ->        { !it },
      '&&': ->(*args) { args.all? },
      '||': ->(*args) { args.any? },

      first:  ->(lst)               { lst[0] },
      rest:   ->(lst)               { lst[1..] || [] },
      len:    ->                    { it.length },
      empty?: ->(lst)               { lst.is_a?(Array) && lst.empty? },
      cons:   ->(*elts)             { elts.flatten 1 },
      slice:  ->(arr, start, stop)  { arr[start...stop] },
      range:  ->(start, stop)       { (start...stop).to_a },
      nth:    ->(lst, idx)          { lst[idx] },

      lst:   ->(*args)    { [args].flatten },
      to_s:  ->(*args)    { args.join(' ') },
      to_i:  ->           { it.to_i },
      splat: ->(fn, lst)  { fn.call(*lst) },

      put:   ->           { print it },
      putln: ->           { puts it },
      pp:    ->           { p it },
      get:   ->           { gets }
    }
  end
end

# ── Entry point ───────────────────────────────────────────────────────────────

interpreter = Interpreter.new

source = ARGV[0] ? File.read(ARGV[0]) : gets(nil)

expressions, = interpreter.lex(source.strip)

interpreter.run(expressions)

# p interpreter.env.keys
