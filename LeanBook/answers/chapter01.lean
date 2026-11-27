/-
Copyright (c) 2026 Sho Sonoda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sho Sonoda
-/
/-
# 第 1 章　演習問題の解答

第 1 章「基本構文」の演習問題の解答例です．
それぞれ，証明項による解答と，タクティクによる解答を示します．
証明図は，証明項を表 1.1 に従って読み戻すと得られます．

**演習 1.1**　仮定 `h : P ∧ Q` を分解し，順序を入れ替えて組にします．
使う規則は，下から順に $(\to I)$，$(\land I)$，$(\land E_2)$ と $(\land E_1)$ です．
-/
import LeanBook.basic.chapter01

namespace Chapter01.Answers

example (P Q : Prop) : P ∧ Q → Q ∧ P :=
  fun h => ⟨h.right, h.left⟩

example (P Q : Prop) : P ∧ Q → Q ∧ P := by
  intro h
  obtain ⟨hP, hQ⟩ := h
  constructor
  · exact hQ
  · exact hP

/-
**演習 1.2**　仮定 `h : P ∨ Q` で場合分けします．
`P` の場合は右から，`Q` の場合は左から，`Q ∨ P` を導入します．
-/

example (P Q : Prop) : P ∨ Q → Q ∨ P :=
  fun h =>
    match h with
    | Or.inl hP => Or.inr hP
    | Or.inr hQ => Or.inl hQ

example (P Q : Prop) : P ∨ Q → Q ∨ P := by
  intro h
  rcases h with hP | hQ
  · right
    exact hP
  · left
    exact hQ

/-
**演習 1.3**　`P` を仮定し，`h₁` と `h₂` を順に適用します．
関数の合成にあたります．
-/

example (P Q R : Prop) (h₁ : P → Q) (h₂ : Q → R) : P → R :=
  fun hP => h₂ (h₁ hP)

example (P Q R : Prop) (h₁ : P → Q) (h₂ : Q → R) : P → R := by
  intro hP
  apply h₂
  apply h₁
  exact hP

/-
**演習 1.4**　`¬ ¬ P` は `¬ P → False` です．
`¬ P` の証明 `hn` を仮定し，`hn` を `hP` に適用して矛盾を得ます．
使っているのは否定の導入と否定の除去だけで，古典論理は使っていません．
-/

example (P : Prop) (hP : P) : ¬ ¬ P :=
  fun hn => hn hP

example (P : Prop) (hP : P) : ¬ ¬ P := by
  intro hn
  exact hn hP

/-
**演習 1.5**　全称の除去で `h` を `a` に適用し，含意の除去で `ha` に適用します．
-/

example (α : Type) (P Q : α → Prop)
    (h : ∀ x : α, P x → Q x) (a : α) (ha : P a) : Q a :=
  h a ha

example (α : Type) (P Q : α → Prop)
    (h : ∀ x : α, P x → Q x) (a : α) (ha : P a) : Q a := by
  apply h
  exact ha

/-
**演習 1.6**　`x` を任意に取り，`P x` を仮定します．
すると `∃ x, P x` が導入できるので，仮定 `h` と矛盾します．
-/

example (α : Type) (P : α → Prop) (h : ¬ ∃ x : α, P x) : ∀ x : α, ¬ P x :=
  fun x hx => h ⟨x, hx⟩

example (α : Type) (P : α → Prop) (h : ¬ ∃ x : α, P x) : ∀ x : α, ¬ P x := by
  intro x hx
  apply h
  exact ⟨x, hx⟩

/-
**演習 1.7**　`e₂ : b = c` を使って，`e₁ : a = b` の中の `b` を `c` に置き換えます．
-/

example (α : Type) (a b c : α) (e₁ : a = b) (e₂ : b = c) : a = c :=
  e₂ ▸ e₁

example (α : Type) (a b c : α) (e₁ : a = b) (e₂ : b = c) : a = c := by
  rw [e₁]
  exact e₂

/-
**演習 1.8**　`h : ¬ (P ∨ ¬ P)` を仮定します．
このもとで `¬ P` を示します．
`P` を仮定すると `P ∨ ¬ P` が左から導入でき，`h` と矛盾するからです．
`¬ P` が示せたので，`P ∨ ¬ P` が右から導入でき，再び `h` と矛盾します．
-/

example (P : Prop) : P ∨ ¬ P :=
  Classical.byContradiction (fun h => h (Or.inr (fun hP => h (Or.inl hP))))

example (P : Prop) : P ∨ ¬ P := by
  apply Classical.byContradiction
  intro h
  have hnP : ¬ P := by
    intro hP
    exact h (Or.inl hP)
  exact h (Or.inr hnP)

end Chapter01.Answers
