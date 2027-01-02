# 4. 查找定理、数学结构与相关战术

```lean
import Mathlib.Tactic
import Mathlib.Data.Set.Basic
```


在 Lean 中形式化数学，与其说是记住成百上千个定理的名字，不如说是知道*去哪里找*以及*该用哪个自动化战术*。本节汇集了搜索工具、能让猜测奏效的命名约定，以及主要的自动化战术。

## 4.1 查找定理

### 4.1.1 去哪里查找

回想第 1 讲中的 `#check` 与 `#eval`。除了检视一个已知的名字，这些资源还能帮你*找到*一个名字：

- `#check` / `#print` 在编辑器中检视一个名字；`#help tactic t` 给出某个战术的文档；
- *Mathlib 文档*（mathlib4_docs）：官方文档，按定理名搜索；
- *LeanSearch*（leansearch.net）：按自然语言或形式化陈述做语义搜索；
- *Loogle*（loogle.lean-lang.org）：按定理的*类型*搜索；
- *Zulip 聊天*（leanprover.zulipchat.com）：向社区提问。

还有两个可直接在编辑器中使用的提示：`exact?`（建议一个能闭合当前目标的项）和 `apply?`（建议一个可用的定理）。

```lean
#check Nat.add_comm
#help tactic simp

example (a b : Nat) : a + b = b + a := by
  exact?

example (a b : Nat) : a + b = b + a := by
  apply?

example (a b : Nat) : a + b = b + a := by
  exact Nat.add_comm a b
```

### 4.1.2 命名约定

Mathlib 的名字遵循若干约定，使人能猜出引理：

- 证明 / 定理（`p : Prop`）：**snake_case**，常形如 `conclusion_of_condition₁_of_condition₂`，例如 `mem_union_of_mem`；
- 类型与命题：**UpperCamelCase**，例如 `Nat`、`Nonempty`、`ExSemigroup`；
- 大多数其他项：**lowerCamelCase**；
- 定理 `A → B → C` 按其返回类型 `C` 命名。

常见符号的名字：`∫` `∈` 是 `mem`，`∪` 是 `union`，`∩` 是 `inter`，`∅` 是 `empty`，`+` 是 `add`，`*` 是 `mul`，`≤` 是 `le`，`<` 是 `lt`，`⁻¹` 是 `inv`，`∑` 是 `sum`。因此对于 `x ∈ s ∪ t → x ∈ s ∨ x ∈ t`，你会去找 `Set.mem_union`。

```lean
variable {α : Type}

example (s t : Set α) (x : α) : x ∈ s ∪ t ↔ x ∈ s ∨ x ∈ t := by
  simp only [Set.mem_union]

example (s t : Set α) (x : α) : x ∈ s → x ∈ s ∪ t := by
  exact Set.mem_union_left t
```

## 4.2 数学结构

数学中的大多数定义都遵循同一模式：一个*载体*类型、其上的若干*运算*，以及这些运算所满足的*公理*。在第 3 讲中我们看到，`structure` 恰好把这些数据打包进一个单一类型。本节我们先学习如何把这样的结构重新包装成*类*（class）并配上*实例*（instance），使 Lean 能根据上下文自动填充它们。随后我们用 Mathlib 中相应的类，概览三类经典的数学结构——序结构、代数结构与拓扑结构，形式化*集合*与*子类型*，最后用我们自己的类搭建一个小型代数层级。

### 4.2.1 动机：从 `structure` 到 `class`

回想第 3 讲中的 `structure`：`structure`（或 `record`）是恰好只有一个构造子的归纳类型，其构造子的各参数称为*字段*。

```lean
structure ExAdd (α : Type) where
  add : α → α → α

-- 若要在 `ExAdd` 中使用 `add`，必须显式传入一个参数
def DoubleAdd {α : Type} (s : ExAdd α) (a : α) : α := s.add a a

-- 但对于 `class`，可以（以实例方式）隐式使用它
class ExAdd' (α : Type) where
  add : α → α → α

#check @ExAdd.add  -- (s : ExAdd α)      显式
#check @ExAdd'.add -- [self : ExAdd' α]  实例隐式

def DoubleAdd' {α : Type} [ExAdd' α] (a : α) : α := ExAdd'.add a a
```

注意，实例隐式参数与普通隐式参数不同。Lean 只能通过其他显式参数来推断普通隐式参数的值。然而，所有实例隐式形式的定义都存放在一个数据库中。

因此，每当需要这样的实例隐式参数时，Lean 都会尝试从该数据库中合成一个合适的实例。结果就是，只要已经存在一个合适的定义，Lean 就能自动推断出它的值。

### 4.2.2 `class`、`instance` 与实例隐式参数

`class` 指定满足该类所需的操作与公理。通常，我们应使用 `instance` 把一个实现登记到实例数据库中。

```lean
class ExSemigroup (α : Type) where
  op : α → α → α
  op_assoc : ∀ a b c : α, op (op a b) c = op a (op b c)

instance : ExSemigroup Nat where
  op := Nat.add
  op_assoc := Nat.add_assoc

def exSquare {α : Type} [ExSemigroup α] (a : α) : α :=
  ExSemigroup.op a a

#eval exSquare 7
#check @exSquare -- {α : Type} → [ExSemigroup α] → α → α

infixl:70 " ⋆ " => ExSemigroup.op -- `70`：数字越大，越先被计算

theorem exSquare_assoc {α : Type} [ExSemigroup α] (a b c : α) :
    (a ⋆ b) ⋆ c = a ⋆ (b ⋆ c) :=
  ExSemigroup.op_assoc a b c
```

### 4.2.3 作为谓词的集合

*谓词*是返回类型为 `Prop` 的函数。`Set α` 是一个包含谓词 `Set.Mem : α → Prop` 的结构体；因此对任意 `s : Set α`，`s.Mem` 就是那个谓词，即 `s.Mem : α → Prop`；语法糖 `x ∈ s` 正是 `s.Mem x`。

```lean
variable (α : Type) (a : α) (s t : Set α)
#print Set
#print Set.Mem

example (s : Set α) (x : α) : s.Mem x = (x ∈ s) := by rfl
example : (s ⊆ t) = (∀ ⦃x : α⦄, x ∈ s → x ∈ t) := by rfl
example : a ∈ s ∩ t ↔ a ∈ s ∧ a ∈ t := by rfl
example : a ∈ s ∪ t ↔ a ∈ s ∨ a ∈ t := by rfl
example : a ∈ s \ t ↔ a ∈ s ∧ a ∉ t := by rfl
example : a ∈ sᶜ ↔ a ∉ s := by rfl
example : a ∉ s ↔ ¬ a ∈ s := by rfl
example : a ∈ Set.univ ↔ True := by rfl -- `Set.univ` 的谓词定义为 `fun _ => True`
example (a : α) : a ∈ (∅ : Set α) ↔ False := by rfl -- `∅` 的谓词定义为 `fun _ => False`
```

我们也可以在集合归属证明上使用通常的命题战术（`rcases`、`constructor`、`left`、`intro`）。

```lean
example (h : a ∈ s ∩ t) : a ∈ s := h.left
example (h₁ : a ∈ s) (h₂ : a ∈ t) : a ∈ s ∩ t := ⟨h₁, h₂⟩
example (r : Set α) (h : a ∈ s ∪ t) (h₁ : s ⊆ r) (h₂ : t ⊆ r) : a ∈ r := by
  rcases h with mem_s | mem_t
  · exact h₁ mem_s
  · exact h₂ mem_t
example : ∀ x : α, x ∈ (Set.univ : Set α) := by intro x; trivial
example : ∀ x : α, x ∉ (∅ : Set α) := by intro x hx; exact hx
#check {x : Nat | ∃ n, 2 * n = x}
```

回想第 3 讲中的 `ext` 战术：它把两个对象相等归约为其各分量相等。对于集合，它把 `s = t` 归约为对任意元素的归属等价性；`Set.ext` 是其底层定理。

```lean
#check Set.ext
example (h : ∀ x, x ∈ s ↔ x ∈ t) : s = t := by
  ext x
  exact h x
```

```lean
-- 像 `f '' s` 与原像 `f ⁻¹' t` 分别由 `Set.mem_image` 与 `Set.mem_preimage` 刻画
example (β : Type) (f : α → β) (b : β) : b ∈ f '' s ↔ ∃ a ∈ s, f a = b :=
  Set.mem_image f s b
example (β : Type) (f : α → β) (t : Set β) (x : α) : x ∈ f ⁻¹' t ↔ f x ∈ t :=
  Set.mem_preimage
```

### 4.2.4 子类型与强制转换

*子类型* `{x : α // P x}` 是形如 `⟨a, h⟩` 的二元组的类型，其中 `a : α`，`h` 是 `P a` 成立的一个证明。与 `∃ x, p x`（位于 `Prop` 中）不同，子类型位于 `Type` 中，因此我们可以通过 `.val`（或 `.1`）提取其值，通过 `.property`（或 `.2`）提取其证明。集合 `s` 可被强制转换为其元素组成的类型 `↑s`；写 `a : s` 会触发这一强制转换（`CoeSort`），它构造出子类型 `{x : α // x ∈ s}`。

```lean
variable (p : α → Prop) (x : s)
#check x.val
#check x.property
#check x.1
#check x.2
#check Subtype.mk

example (s : Set α) (a : s) : α := a.val
example (s : Set α) (a : s) : a.val ∈ s := a.property
```

子类型可以嵌套；只需留意每个 `.val` 与 `.property` 属于哪一层即可。

```lean
variable (y : {x : ℝ // x ≥ 0})
variable (z : {x : {x : ℝ // x ≥ 0} // x.val > 0})
#check z.val        -- {x : ℝ // x ≥ 0}
#check z.property   -- z.val.val > 0
#check z.val.val    -- ℝ
#check z.val.property
```

### 4.2.5 序结构

序结构构成一个层级：先是一个承载关系的数据类，再是逐步加入自反性、传递性、反对称性与全序性的规律类。

```lean
namespace MyOrder

class LE (α : Type) where
  le : α → α → Prop

infixl:50 " ≼ " => MyOrder.LE.le

class Preorder (α : Type) extends LE α where
  le_refl : ∀ a : α, a ≼ a
  le_trans : ∀ a b c : α, a ≼ b → b ≼ c → a ≼ c

class PartialOrder (α : Type) extends Preorder α where
  le_antisymm : ∀ a b : α, a ≼ b → b ≼ a → a = b

class LinearOrder (α : Type) extends PartialOrder α where
  le_total : ∀ a b : α, a ≼ b ∨ b ≼ a

-- `Nat` 上通常的序给出了该层级的一个实例
instance : LinearOrder Nat where
  le := Nat.le
  le_refl := fun a => Nat.le_refl a
  le_antisymm := fun _ _ => Nat.le_antisymm
  le_trans := fun _ _ _ => Nat.le_trans
  le_total := Nat.le_total

-- 在所有这些类的实例中都成立的基本事实
section basic_theorems

variable {α : Type}

theorem le_antisymm_iff [PartialOrder α] {a b : α} : a ≼ b ∧ b ≼ a ↔ a = b := by
  constructor
  · intro h
    apply PartialOrder.le_antisymm a b
    exact h.1
    exact h.2
  · intro h
    rw [h]
    exact ⟨Preorder.le_refl b, Preorder.le_refl b⟩

theorem le_of_not_le [LinearOrder α] {a b : α} (h : ¬ a ≼ b) : b ≼ a := by
  have h' := LinearOrder.le_total a b
  rcases h' with h1 | h2
  contradiction
  exact h2

end basic_theorems

end MyOrder
```

### 4.2.6 代数结构

沿用 Mathlib 的术语，我们先引入承载数据的类 `One`、`Mul` 与 `Inv`，再用 `extends` 在它们之上构建规律类 `Semigroup`、`Monoid` 与 `Group`。

```lean
namespace MyAlgebra

class One (α : Type) where
  one : α

class Mul (α : Type) where
  mul : α → α → α

class Inv (α : Type) where
  inv : α → α
```

记法：`𝟙` 与 `⋄` 是我们这些类的运算。我们避开 `1` 与 `*`，以免破坏 Mathlib 自身的记法。

```lean
infixl:70 " ⋄ " => MyAlgebra.Mul.mul
notation "𝟙" => MyAlgebra.One.one
```

与标准的集合论代数相对照，*半群*是带有一个结合二元运算的*类型*；*幺半群*是带双侧单位元的半群；*群*是带逆元的幺半群。`extends` 会继承父类的字段，并生成下面这些投影。

```lean
class Semigroup (α : Type) extends Mul α where
  mul_assoc : ∀ a b c : α, a ⋄ b ⋄ c = a ⋄ (b ⋄ c)

class Monoid (α : Type) extends Semigroup α, One α where
  one_mul : ∀ a : α, 𝟙 ⋄ a = a
  mul_one : ∀ a : α, a ⋄ 𝟙 = a

class Group (α : Type) extends Monoid α, Inv α where
  inv_mul_cancel : ∀ a : α, Inv.inv a ⋄ a = 𝟙

#check Semigroup
#check Monoid
#check Group

-- 加法幺半群 `ℕ` 是我们 `Monoid` 类的一个实例
instance : Monoid Nat where
  mul := Nat.add
  one := 0
  mul_assoc := Nat.add_assoc
  one_mul := Nat.zero_add
  mul_one := Nat.add_zero

#eval (2 ⋄ 3 : Nat)  -- 5
```

在类的层面只证一次的基本定理。

```lean
section basic_theorems

variable {α : Type}

theorem left_inv_eq_right_inv [Monoid α] {a b c : α}
    (hba : b ⋄ a = 𝟙) (hac : a ⋄ c = 𝟙) : b = c := by
  rw [← Monoid.one_mul c, ← hba, Semigroup.mul_assoc, hac, Monoid.mul_one b]

theorem inv_eq_of_mul [Group α] {a b : α} (h : a ⋄ b = 𝟙) : Inv.inv a = b :=
  left_inv_eq_right_inv (Group.inv_mul_cancel a) h

theorem inv_inv [Group α] (a : α) : Inv.inv (Inv.inv a) = a := by
  apply inv_eq_of_mul
  exact Group.inv_mul_cancel a

theorem mul_inv_cancel [Group α] (a : α) : a ⋄ Inv.inv a = 𝟙 := by
  rw [← Group.inv_mul_cancel (Inv.inv a)]
  rw [inv_inv]

end basic_theorems
```

接下来的各层加入第二个运算。*环*是带有一个对加法满足分配律的结合乘法的加法群；*交换环*还满足 `a ⋄ b = b ⋄ a`；*整环*没有零因子；*域*对所有非零元素都有逆元。

```lean
class Add (α : Type) where
  add : α → α → α

class Zero (α : Type) where
  zero : α

class Neg (α : Type) where
  neg : α → α


infixl:65 " ⊞ " => MyAlgebra.Add.add
notation "𝟘" => MyAlgebra.Zero.zero

class AddSemigroup (α : Type) extends Add α where
  add_assoc : ∀ a b c : α, a ⊞ b ⊞ c = a ⊞ (b ⊞ c)

class AddMonoid (α : Type) extends AddSemigroup α, Zero α where
  zero_add : ∀ a : α, 𝟘 ⊞ a = a
  add_zero : ∀ a : α, a ⊞ 𝟘 = a

class AddGroup (α : Type) extends AddMonoid α, Neg α where
  add_left_neg : ∀ a : α, Neg.neg a ⊞ a = 𝟘

class AddCommGroup (α : Type) extends AddGroup α where
  add_comm : ∀ a b : α, a ⊞ b = b ⊞ a

class Ring (α : Type) extends AddCommGroup α, Monoid α where
  left_distrib : ∀ a b c : α, a ⋄ (b ⊞ c) = a ⋄ b ⊞ a ⋄ c
  right_distrib : ∀ a b c : α, (a ⊞ b) ⋄ c = a ⋄ c ⊞ b ⋄ c
  zero_mul : ∀ a : α, 𝟘 ⋄ a = 𝟘
  mul_zero : ∀ a : α, a ⋄ 𝟘 = 𝟘

class CommRing (α : Type) extends Ring α where
  mul_comm : ∀ a b : α, a ⋄ b = b ⋄ a

class Domain (α : Type) extends CommRing α where
  one_ne_zero : (𝟙 : α) ≠ 𝟘
  mul_eq_zero : ∀ a b : α, a ⋄ b = 𝟘 → a = 𝟘 ∨ b = 𝟘

class Field (α : Type) extends CommRing α, Inv α where
  inv_mul_cancel : ∀ a : α, a ≠ 𝟘 → Inv.inv a ⋄ a = 𝟙
  zero_ne_one : (𝟘 : α) ≠ 𝟙

-- `ℤ` 是整环但不是域；`ℚ` 是域
instance : Domain ℤ where
  add := (· + ·)
  mul := (· * ·)
  one := 1
  zero := 0
  neg := fun a => -a
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_left_neg := Int.add_left_neg
  add_comm := Int.add_comm
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  left_distrib := by intros; ring
  right_distrib := by intros; ring
  zero_mul := Int.zero_mul
  mul_zero := Int.mul_zero
  mul_comm := Int.mul_comm
  one_ne_zero := by norm_num
  mul_eq_zero := fun a b h => Int.mul_eq_zero.mp h

instance : Field ℚ where
  add := (· + ·)
  mul := (· * ·)
  one := 1
  zero := 0
  neg := fun a => -a
  inv := fun a => a⁻¹
  add_assoc := by intros; ring
  zero_add := by intros; ring
  add_zero := by intros; ring
  add_left_neg := by intros; ring
  add_comm := by intros; ring
  mul_assoc := by intros; ring
  one_mul := by intros; ring
  mul_one := by intros; ring
  left_distrib := by intros; ring
  right_distrib := by intros; ring
  zero_mul := by intros; ring
  mul_zero := by intros; ring
  mul_comm := by intros; ring
  inv_mul_cancel := by
    intro a ha
    field_simp [ha]
  zero_ne_one := by norm_num

#eval (2 ⊞ 3 : ℤ)
#eval (2 ⋄ 3 : ℚ)
```

若干标准例子及其在层级中的位置：

- `ℤ` 是交换环也是整环，但不是域：`2` 在 `ℤ` 中没有逆元。
- 对 `n > 1`，`nℤ` 由 `n` 的倍数构成：它对 `⊞`、取负与 `⋄` 封闭，但没有乘法单位元，所以它是 `ℤ` 的一个理想，而不是我们（含单位元）意义下的环。
- 对素数 `p`，`pℤ` 是极大理想；商 `ℤ_p = ℤ / pℤ` 是有 `p` 个元素的域（Mathlib 的 `ZMod p`）。
- `ℚ` 是域；它是 `ℤ` 的分式域。

在 Mathlib 中对应的类是 `Ring`、`CommRing`、`IsDomain` 与 `Field`；`ℤ`、`ℚ` 与 `ZMod p` 开箱即带这些类的实例。

由于时间所限，我们这里不讨论具体定理；寒假期间可能会有补充材料。

```lean
-- 代数结构与序结构也可以结合使用
class OrderedGroup (α : Type) extends Group α, PartialOrder α where
  mul_le_mul : ∀ a b u v : α, a ≤ b → u ⋄ a ⋄ v ≤ u ⋄ b ⋄ v

class LinearOrderedGroup (α : Type) extends OrderedGroup α, LinearOrder α

end MyAlgebra
```

## 4.3 相关战术

有两类日常工具能让 Lean 证明变得简短：对*定义相等性*（即 `rfl` 所依赖的计算）的理解，以及一套用于算术与代数的*自动化战术*工具箱。我们先从定义相等性与转换讲起，再概览这些战术。

### 4.3.1 定义相等：`rfl`、`show` 与 `change`

回想第 2、3 讲中我们一直用 `rfl` 闭合形如 `t = t` 的目标，并用 `rw`（第 2.4 节）按等式重写。二者都依赖同一个底层概念——*定义相等性*，现在我们把它讲清楚：若内核能在不使用任何定理的情况下把两个项归约到相同正规形，则二者定义相等。这是由计算作出的判断，而非需要证明的命题。主要的归约有：

- *β 归约*：`(fun x => t) a` 归约为 `t[a/x]`；
- *δ 归约*：把定义 `f` 展开为其函数体；
- *ι 归约*：在构造子上归约 `match` / 递归子。

`rfl` 成功的充要条件是两侧定义相等。

```lean
example (y : Nat) : (fun x : Nat => x + 1) y = y + 1 := by
  rfl -- β 归约

def doubleN (n : Nat) : Nat := n + n

example : doubleN 7 = 14 := by
  rfl -- δ 归约

example : (match Nat.succ 3 with | 0 => 0 | Nat.succ k => k) = 3 := by
  rfl -- ι 归约
```

`n + 0 = n` 由 `rfl` 成立，但当 `n` 是变量时 `0 + n = n` 并*不*归约，因此需要一个用归纳法证明的定理。

```lean
example (n : Nat) : n + 0 = n := by
  rfl -- 定义相等

example (n : Nat) : 0 + n = n := by
  rfl -- 并非定义相等

example (n : Nat) : 0 + n = n := by
  rw [Nat.zero_add]
```

归约后 `rfl` 会自动闭合 `t = t`。不过我们也可以用 `show` 或 `change` 把归约显式写出来。

```lean
example (n : Nat) : n + 1 = Nat.succ n := by
  show Nat.succ n = Nat.succ n
  rfl

example (n : Nat) : n + 1 = Nat.succ n := by
  change Nat.succ n = Nat.succ n
  rfl

-- 在较新版本的 Lean（4.22.0 之后）中，二者的用法有细微差别
-- 我们也可以用 `change T at h` 把假设 `h` 的类型改成 `T`

example (h : 2 + 2 = 4) : True := by
  change 4 = 4 at h
  trivial
```

`show` 与 `change` 在 linter 上也有区别：`show` 被列入白名单，而 `change` 未被列入（Unused tactic）。

```lean
example (a : Nat) : a = a ∧ 2 + 2 = 4 := by
  constructor
  · rfl
  · show 2 + 2 = 4 -- `show` 在白名单中
    rfl

example (a : Nat) : a = a ∧ 2 + 2 = 4 := by
  constructor
  · rfl
  · change 2 + 2 = 4 -- `change` 不在白名单中（Unused tactic）
    rfl
```

`show` 也可用于为目标提供一个证明项，当目标较复杂、或你想指定某种证明策略时很有用。例如：

```lean
example : 1 + (2 + 2) = 5 := by
  rw [show 2 + 2 = 4 from rfl]

example : 1 + (2 + 2) = 5 := by
  rw [change 2 + 2 = 4 from rfl]
```

### 4.3.2 转换模式：`conv` 导航

```lean
example (a b c : Nat) : a * (b * c) = a * (c * b) := by
  rw [Nat.mul_comm]
  sorry
```

有时 `rw` 会命中*错误*的位置：`rw [Nat.mul_comm]` 在 `a * (b * c) = a * (c * b)` 中先重写最外层乘积，而不是内层的 `b * c`。更糟的是，在约束子（如 `fun` 或 `∀`）之下重写用普通 `rw` 会失败。

*转换模式*通过让我们导航到特定子项并在那里操作，解决了这两个问题。用 `conv` 进入转换模式，在其中使用导航命令，后接 `rw`、`simp`、`rfl` 等。

```lean
example (a b c : Nat) : a * (b * c) = a * (c * b) := by
  conv =>
    lhs -- `lhs` / `rhs` 移动到关系的左 / 右侧
    congr
    -- 按头函数每个非依赖的显式参数，把目标拆成若干子目标
    · rfl -- 头部的 `a` 已经正确
    · rw [Nat.mul_comm] -- 只重写内层的 `b * c`
```

`conv in pat =>` 直接跳到与 `pat`（模式）匹配的子项，省去手动 `lhs`/`congr` 的导航。像 `_ * c` 这样的通配符也可用。

```lean
example (a b c : Nat) : a * (b * c) = a * (c * b) := by
  conv in b * c => rw [Nat.mul_comm]

example (a b c : Nat) : a * (b * c) = a * (c * b) := by
  conv in  _ * c => rw [Nat.mul_comm]

example (a b c : Nat) : a * (b * c) = a * (c * b) := by
  conv =>
    lhs
    arg 2 -- 进入应用的第 `i` 个显式参数
    rw [Nat.mul_comm]

-- 我们也可以用 `conv at h` 重写一个假设
example (a b c : Nat) (h : a * (b * c) = a * (b * a)) :
  a * (c * b) = a * (b * a) := by
  conv at h in b * c => rw [Nat.mul_comm]
  exact h
```

### 4.3.3 与代数结构相关的自动化战术

`simp`（第 3 讲已用过）反复使用带 `@[simp]` 标记的定理（等式与当且仅当引理）重写，并展开你传入的定义。需要更精确时，`simp only [...]` 限制规则集；`simp at h` / `simp at *` 还会化简假设。

```lean
example (x y z : Nat) : (x + 0) * (0 + y * 1 + z * 0) = x * y := by
  simp

example (x y z : Nat) (p : Nat → Prop) (h : p (x * y)) : p ((x + 0) * (0 + y * 1 + z * 0)) := by
  simp
  exact h
```

`linarith` 用反证法求解有序环上的线性算术；`nlinarith` 额外加入平方等非线性事实。它是一个终结性战术——要么闭合目标，要么失败。可用 `linarith [h₁, h₂]` 给它补充额外事实。注意变量之积不是线性的，必要时须先重写。

```lean
example {a b c d : ℝ} (h1 : a < b) (h2 : b ≤ c) (h3 : c = d) : a + a < d + b := by
  linarith

example {x : ℝ} (h : x ≤ -3) : x ^ 2 ≥ 9 := by
  nlinarith

example {x y : ℝ} (h1 : x = 5) (h2 : 1 ≤ y) : x * y + x ≥ 10 := by
  rw [h1] -- 消去非线性乘积 x * y
  linarith
```

`norm_num` 计算数值表达式（并调用 `simp` 做就近化简）；它不处理浮点字面量。`positivity` 通过拆解表达式并调用 `norm_num` 来证明 `0 ≤ x`、`0 < x`、`x ≠ 0` 这类目标。

```lean
example : (1 : ℝ) + 1 = 2 := by norm_num
example : ¬ (5 : ℤ) ∣ 12 := by norm_num
example : |(3 : ℝ) - 7| = 4 := by norm_num
example {a : ℤ} (ha : 3 < a) : 0 ≤ a ^ 3 + a := by positivity
```

`ring` / `ring_nf` / `noncomm_ring` 把（交换或非交换）环中的多项式表达式化为正规形；`abel` 处理加法交换群；`group` 处理群。它们常需先用 `rw` 或 `simp` 去掉除法或未解释的函数。

```lean
example {x y : ℤ} : (x + y) ^ 2 = x ^ 2 + 2 * x * y + y ^ 2 := by ring
example {R : Type} [Ring R] (a b : R) :
    (a + b) ^ 2 = a ^ 2 + b ^ 2 + a * b + b * a := by noncomm_ring
example {G : Type} [AddCommGroup G] (a b : G) :
    2 • (a - b) + a + b = 3 • a - b := by abel
```

`field_simp` 清除除法与逆元，通常后接 `ring`。`omega` 判定 `Nat` 上的 Presburger 算术，即关于整数的一阶理论，只含加法（+）、序关系（<）以及常数 0 和 1。在 Presburger 算术中可以写诸如 `3x` 的常数倍，但这并不意味着存在像 `xy` 这样的变量相乘。

```lean
example (x : ℝ) (h : x > 0) : 1 / x + 1 = (x + 1) / x := by
  field_simp
  ring

example {x : Nat} : x ≥ 1 → x + 1 ≤ 2 * x := by omega
example {x : Nat} : x ≥ 2 → x / 2 ≤ x - 1 := by omega
example : 5 % 2 = 1 := by omega
```
