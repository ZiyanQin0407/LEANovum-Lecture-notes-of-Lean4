# 3. 归纳类型、递归与结构体

```lean
import Mathlib.Tactic
```


这一讲我们仔细考察支撑这一切的机制：`inductive` 声明。
然后我们学习如何用递归定义函数、用归纳证明事实，以及为什么 Lean 坚持每个递归定义都必须终止。
最后我们认识 `structure`，一种带命名字段的便捷归纳类型。

## 3.1 归纳类型

`inductive` 声明通过列出其*构造子*来引入一个新类型。一般形式为

```text
inductive Foo where
  | constructor₁ : ... → Foo
  | constructor₂ : ... → Foo
  | ...
```

- 每个构造子的类型都是 `... → Foo`。
  构造子是接受若干参数、返回所定义的归纳类型 `Foo` 的一个元素的函数。
  无参数的构造子本身就是 `Foo` 的元素。
- （*闭包*性质）类型 `Foo` 是对这些构造子封闭的*最小*类型，
  它*只*包含构造子所能构造出的东西。

下面是前几讲中一些简单归纳类型的例子：

```lean
namespace InductiveExample

inductive Bool where
  | true  : Bool
  | false : Bool

inductive Exists {α : Sort u} (p : α → Prop) : Prop where
  | intro (w : α) (h : p w) : Exists p

end InductiveExample
```

每个 `inductive` 声明都免费带来两样东西：

- 构造子是*引入规则*（如何构造数据）；
- Lean 自动生成递归子 `Foo.rec`，即*消去规则*。

### 3.1.1 枚举类型

最简单的归纳类型只有有限个无参数的构造子。例如，星期恰好是七个值之一。

```lean
inductive Weekday where
  | sunday : Weekday
  | monday : Weekday
  | tuesday : Weekday
  | wednesday : Weekday
  | thursday : Weekday
  | friday : Weekday
  | saturday : Weekday
```

也可以简写成下面这样：

```lean
inductive Weekday' where
  | sunday
  | monday
  | tuesday
  | wednesday
  | thursday
  | friday
  | saturday

#check Weekday.sunday
#check Weekday.tuesday
#check Weekday.rec -- 自动生成的递归子
```

第二个枚举例子是内建的 `Bool`，其构造子是 `false` 和 `true`。

```lean
#check Bool.false
#check Bool.true
#print Bool

#check Bool.rec
```

要从归纳类型定义一个函数，我们用 `match ... with` 为每个构造子给出一个分支。
在逻辑上，`match` 被编译为生成的递归子；在计算上，它的行为类似函数式语言里的模式匹配。

```lean
def dayNumber (d : Weekday) : Nat :=
  match d with
  | Weekday.sunday => 1
  | Weekday.monday => 2
  | Weekday.tuesday => 3
  | Weekday.wednesday => 4
  | Weekday.thursday => 5
  | Weekday.friday => 6
  | Weekday.saturday => 7

#eval dayNumber Weekday.sunday
#eval dayNumber Weekday.friday
```

```lean
def nextDay (d : Weekday) : Weekday :=
  match d with
  | Weekday.sunday => Weekday.monday
  | Weekday.monday => Weekday.tuesday
  | Weekday.tuesday => Weekday.wednesday
  | Weekday.wednesday => Weekday.thursday
  | Weekday.thursday => Weekday.friday
  | Weekday.friday => Weekday.saturday
  | Weekday.saturday => Weekday.sunday

def prevDay (d : Weekday) : Weekday :=
  match d with
  | Weekday.sunday => Weekday.saturday
  | Weekday.monday => Weekday.sunday
  | Weekday.tuesday => Weekday.monday
  | Weekday.wednesday => Weekday.tuesday
  | Weekday.thursday => Weekday.wednesday
  | Weekday.friday => Weekday.thursday
  | Weekday.saturday => Weekday.friday

theorem next_prev (d : Weekday) : nextDay (prevDay d) = d :=
  match d with
  | Weekday.sunday => rfl
  | Weekday.monday => rfl
  | Weekday.tuesday => rfl
  | Weekday.wednesday => rfl
  | Weekday.thursday => rfl
  | Weekday.friday => rfl
  | Weekday.saturday => rfl

-- `cases` tactic 一行就能完成同样的分情况讨论：
theorem next_prev' (d : Weekday) : nextDay (prevDay d) = d := by
  cases d <;> rfl -- 等价地，`cases d` 为每个构造子生成一个子目标，然后用 `rfl`
```

### 3.1.2 带参数的构造子

构造子可以携带数据。对比标准库里的类型：

- `Prod` 有*一个*构造子 `mk : α → β → Prod α β`（序对打包两个值，类似合取）；
- `Sum` 有*两个*构造子 `inl : α → Sum α β` 和 `inr : β → Sum α β`（值来自其中一侧，类似析取）；
- `Option α` 有 `none` 和 `some : α → Option α`，用来刻画可能缺失的结果。

```lean
#print Prod -- `structure` 是恰好只有一个构造子（其参数称为 *fields*）的归纳类型。
-- 我们会在 3.4 节看到更多关于 `structure` 的内容。
#check Prod.rec--motive : α × β → Sort u_1

def prod_example (p : Bool × Nat) : Nat :=
  match p with
  | (b, n) => cond b (2 * n) (2 * n + 1)
    -- 若 `b` 为 true，返回 `2 * n`；若为 false，返回 `2 * n + 1`。

#eval prod_example (true, 3)
#eval prod_example (false, 3)

#print Sum
#check Sum.rec--motive : α ⊕ β → Sort u_1

#print Option
#check Option.rec--motive : Option α → Sort u_1
```

### 3.1.3 带递归的类型

有趣的情形是某个构造子接受一个与正在定义的类型相同的参数。自然数是典型例子：
`zero` 是基元素，`succ` 把任意自然数映成一个新自然数。这正是皮亚诺公理化。
我们来看看标准库的定义。

```lean
#print Nat

#check Nat.rec
#check Nat.recOn -- 逻辑上等价，只是把项 `t` 放在第一个参数的位置。
```

`List α` 是另一个基础的递归归纳类型：`nil` 是空表，`cons h t` 把表头 `h : α` 接到表尾 `t : List α` 前面。

```lean
#print List
#check List.rec
```

构造子是*自由生成*的：它们单射且值域互不相交。
`injection` tactic 可以消去构造子，或者从两个不同构造子相等推出矛盾。

```lean
example (m n : Nat) (h : Nat.succ (Nat.succ m) = Nat.succ (Nat.succ n)) : m = n := by
  injection h with h'
  injection h' with h''

example (m : Nat) (h : Nat.succ m = 0) : False := by
  injection h
```

## 3.2 递归与终止

### 3.2.1 结构递归

我们可以在 `Nat` 上用结构递归定义函数。
一般地，结构递归只能使用由构造子给出的那些部分。
对 `Nat` 而言，构造子是 `zero` 和 `succ`。
我们可以对 `succ` 里面的那个参数递归。

```lean
def padd (m n : Nat) : Nat :=
  match n with
  | Nat.zero => m
  | Nat.succ n => Nat.succ (padd m n)

-- 两条定义方程都直接由 `rfl` 成立：
example (m : Nat) : padd m Nat.zero = m := rfl
example (m n : Nat) : padd m (Nat.succ n) = Nat.succ (padd m n) := rfl

#eval padd 2 3
```

```lean
def pmul (m n : Nat) : Nat :=
  match n with
  | Nat.zero => Nat.zero
  | Nat.succ n => padd (pmul m n) m

#eval pmul 3 4
```

### 3.2.2 良基递归

```lean
def natDiv (x y : Nat) : Nat :=
  if h : 0 < y ∧ y ≤ x then
    have : x - y < x := Nat.sub_lt (Nat.lt_of_lt_of_le h.1 h.2) h.1
    -- 在假设 `h` 下证明 `x - y < x`
    natDiv (x - y) y + 1
  else 0

#eval natDiv 8 2
#eval natDiv 2 8
```

这个定义无需额外标注就能通过。

然而，递归参数是 `x - y`，
它并不是我们能直接从构造子 `zero` 或 `succ` 得到的东西。
所以这个例子不是结构递归。
Lean 是通过良基递归接受它的。

本质上，我们可以用 `termination_by` 和 `decreasing_by` 显式写出终止度量与递减证明：

- `termination_by` 选择用于终止检查的度量（默认是*字典序*）。
- `decreasing_by` 证明每次递归调用都严格变小。

```lean
def natDiv' : Nat → Nat → Nat
  | x, y =>
    if h : 0 < y ∧ y ≤ x then natDiv' (x - y) y + 1 else 0
termination_by x _ => x -- 度量取第一个参数 x；忽略 y
-- 可以更复杂，例如对字典序写 `termination_by x y => (x, y)`。
decreasing_by -- 在假设 `h` 下证明 `x - y < x`
  exact Nat.sub_lt (Nat.lt_of_lt_of_le h.1 h.2) h.1
```

### 3.2.3 什么会被拒绝，以及为什么

下面的定义会被 Lean **拒绝**，因为递归调用在任何良基序下都没有变小：

```lean
def loop (n : Nat) : Nat := loop (n + 1) -- 被拒绝
def bad  (n : Nat) : Nat := bad n           -- 被拒绝
```

为什么系统必须如此严格？如果接受一个不终止的定义，
我们就能定义一个 `False` 的项，从而证明*任意*命题（回想第 2 讲的 `False.elim`）。
整个逻辑会崩塌：每个陈述，无论真假，都变得可证。

这并非理论上的担忧。`decreasing_by sorry` 让 Lean *信任*递归调用在变小，而不加检查。
就像 `axiom` 或 `sorry` 一样，它引入 `sorryAx` 并立刻破坏一致性：

```lean
def unsound (x : Nat) : Nat :=
  unsound (x + 1)
decreasing_by sorry

#check unsound 0
#print axioms unsound -- [sorryAx]
```

与第 2 讲对比：`sorry` 是未完成证明的占位符，
`decreasing_by sorry` 是未完成终止证明的占位符。
二者都不属于完成的形式化。

## 3.3 归纳证明

`induction` tactic 把递归子应用到目标上。对 `Nat` 它产生两个子目标：
- *基例*（`zero`），直接证明；
- *归纳步*（`succ n`），其中可以使用*归纳假设*（IH）：已经对 `n` 证明过的陈述。

我们先把 `padd` 的两条定义方程记为定理，两者都由 `rfl` 成立。
给它们命名后，`rw` 就能一次展开 `padd` 一步，使证明简短易读。

```lean
lemma padd_zero (m : Nat) : padd m Nat.zero = m := rfl
lemma padd_succ (m n : Nat) : padd m (Nat.succ n) = Nat.succ (padd m n) := rfl

theorem padd_zero_left (n : Nat) : padd Nat.zero n = n := by
  induction n with
  | zero => rfl
  | succ n h_k => rw [padd_succ] ; rw [h_k] -- rw [padd_succ, h_k]

theorem padd_succ_left (m n : Nat) : padd (Nat.succ m) n = Nat.succ (padd m n) := by
  induction n with
  | zero => rfl
  | succ n h_k => rw [padd_succ]; rw [h_k]; rw [padd_succ]-- rw [padd_succ, h_k, padd_succ]

theorem padd_comm (m n : Nat) : padd m n = padd n m := by
  induction n with
  | zero => rw [padd_zero, padd_zero_left]
  | succ n h_k => rw [padd_succ, h_k, padd_succ_left]
```

证明下一个定理时，必须注意对哪个变量做归纳。

```lean
theorem padd_assoc (m n k : Nat) : padd (padd m n) k = padd m (padd n k) := by
  induction k with
  | zero => rfl
  | succ k h_i => rw [padd_succ, h_i, padd_succ, padd_succ]
```

*教训：*当证明走不通时，检查递归定义接受的是哪个参数。
这里若对 `m` 归纳，得到的归纳假设是关于 `padd` 的，而不是关于递归步的。

对 `List α`，`induction` 给出一个 `nil` 基例和一个 `cons a as` 归纳步，
并带有关于表尾 `as` 的归纳假设。和 `Nat` 一样，
我们写出 `List.append`（它对第一个参数递归）的两条定义方程并在证明中使用它们。

```lean
example (as bs : List α) : as ++ bs = as ++ bs := rfl

example (as bs cs : List α) : (as ++ bs) ++ cs = as ++ (bs ++ cs) := by
  induction as with
  | nil => rfl
  | cons a as h_k => simp [h_k]
```

一个求表长的函数，以及「拼接使长度相加」这一事实。
`cons` 分支使用归纳假设 `h_k` 与 `Nat.succ_add`。

```lean
def len : List α → Nat
  | [] => 0
  | _ :: as => Nat.succ (len as)

example (as bs : List α) : len (as ++ bs) = len as + len bs := by
  induction as with
  | nil => simp [len]
  | cons a as h_k => simp [len, h_k, Nat.succ_add]
```

## 3.4 结构体与记录

### 3.4.1 声明结构体

`structure`（或 `record`）是恰好只有一个构造子、且其参数称为*字段*的归纳类型。

`structure` 命令是一个前端：
它生成类型本身、构造子 `mk`、每个字段的投影函数、一个递归子，以及一个同名的命名空间。
结构体是打包数学对象（如点或代数结构）的自然方式。

对三维空间中的一个点，我们给三个字段起名并指定类型。
`@[ext]` 注册一条外延性定理：两个点只要坐标相等就相等。

```lean
@[ext]
structure Point where
  x : ℝ
  y : ℝ
  z : ℝ

#check Point.mk
#check Point.x
-- Point.mk 是唯一的构造子；x、y、z 是字段。
#check Point.ext
```

### 3.4.2 构造、访问与更新字段

构造一个 `Point` 有若干方式。命名字段形式 `{ x := ..., y := ... }` 通常最清楚，
因为字段顺序无关，而且 Lean 能从上下文推断出结构体类型。

```lean
def p : Point where
  x := 2
  y := -1
  z := 4

def p' : Point := ⟨2, -1, 4⟩   -- 匿名构造子
def p'' : Point := Point.mk 2 (-1) 4

-- 若愿意，可以给构造子改名（用 `build` 代替 `mk`）。
structure Point' where build ::
  x : ℝ
  y : ℝ
  z : ℝ

#check Point'.build
#check Point'.build 2 (-1) 4

#check p.x--`p.x ` 是 `Point.x p` 的简写
#eval p.x
```

我们避免对实数依赖 `#eval`。
Lean 的实数由柯西序列构造。
某些实数构造可以被求值，但一般我们用证明来检查相等，例如 `rfl`。

```lean
example : p.x = 2 := rfl
example : p.y = -1 := rfl
example : p.z = 4 := rfl
```

`ext` tactic 把两个结构体的相等归约为它们各字段的相等。

```lean
example (a b : Point) (hx : a.x = b.x) (hy : a.y = b.y) (hz : a.z = b.z) : a = b := by
  ext
  · exact hx
  · exact hy
  · exact hz
```

`{ p with field := value }` 通过覆盖某些字段、其余从 `p` 复制来构造一个新结构体。
这比手工重建每个字段方便得多。

```lean
def shifted : Point := { p with y := 3 }
example : shifted.y = -1 := sorry
-- `shifted` 定义为 `{ p with y := 3 }`，所以 `shifted.y` 是 `3`，而不是 `-1`。
example : shifted.y = 3 := rfl
example : shifted.x = 2 := rfl
example : ({ p with x := 10, z := 0 } : Point).z = 0 := rfl
```

我们可以用普通 `def` 在结构体上定义运算，并用 `ext` 证明其性质。

```lean
def addPoint (a b : Point) : Point :=
  ⟨a.x + b.x, a.y + b.y, a.z + b.z⟩

example (a b : Point) : (addPoint a b).x = a.x + b.x := rfl
example (a b : Point) : addPoint a b = addPoint b a := by
  rw [addPoint, addPoint]
  ext <;>
  dsimp <;> -- 定义性化简
  apply add_comm
```

### 3.4.3 把数据与约束打包在一起

```lean
-- 结构体可以带有 `Prop` 类型的字段，对数据施加约束。
structure IsLinear (f : ℝ → ℝ) where
  is_additive : ∀ x y, f (x + y) = f x + f y
  preserves_mul : ∀ x c, f (c * x) = c * f x

-- 结构体可以继承另一个结构体，在继承父字段的同时增加新字段。
structure ColorPoint extends Point where
  c : Nat

#check ColorPoint.toPoint
#check ({ x := 1, y := 2, z := 3, c := 0 } : ColorPoint).x
```

那么为什么用 `structure`，而不是积类型 `ℝ × ℝ × ℝ` 或子类型 `{ p : ℝ × ℝ × ℝ // ... }`？
结构体为各分量赋予自定义的名字，并隐藏底层表示：
只依赖接口的证明在表示改变时依然有效，
而 `extends` 让我们构建层级，使关于父类型的定理能应用到子类型上。
