/-
Copyright (c) 2026 Sho Sonoda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sho Sonoda
-/
/-
# 第 4 章　演習問題の解答

第 4 章「Mathlib の使い方」の演習問題の解答例です．

**演習 4.1**　`Continuous.mul` の主張は，次のように読めます．

- 結論：`Continuous (f * g)`．関数 `f` と `g` の積は連続である．
- 明示的な仮定：`hf : Continuous f` と `hg : Continuous g`．`f` と `g` は連続である．
- 型クラスの仮定：`[TopologicalSpace M]`，`[Mul M]`，`[ContinuousMul M]`，`[TopologicalSpace X]`．`M` は位相と掛け算をもち，掛け算は連続である．`X` は位相をもつ．
- 暗黙の引数：型 `M`，`X` と，関数 `f g : X → M`．

日本語の文にすると，「掛け算が連続であるような位相空間 `M` に値をとる 2 つの連続関数の積は，連続である」となります．

**演習 4.2**　`f * g` の連続性は `Continuous.mul` から，それと `f` の和の連続性は `Continuous.add` から得られます．
-/
import LeanBook.basic.chapter04

namespace Chapter04.Answers

open Filter Topology

example (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => f x * g x + f x) :=
  (hf.mul hg).add hf

example (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => f x * g x + f x) := by
  fun_prop

/-
**演習 4.3**　「写像が逆元を保つ」という定理なので，名前は `map_inv` と推測できます．
-/

example {G H : Type*} [Group G] [Group H] (f : G →* H) (a : G) : f a⁻¹ = (f a)⁻¹ := by
  exact map_inv f a

/-
**演習 4.4**　`ext x` で要素についての同値に直し，両方向を示します．
-/

example {α : Type*} (s t u : Set α) : s ∩ (t ∪ u) = (s ∩ t) ∪ (s ∩ u) := by
  ext x
  constructor
  · rintro ⟨hs, ht | hu⟩
    · left
      exact ⟨hs, ht⟩
    · right
      exact ⟨hs, hu⟩
  · rintro (⟨hs, ht⟩ | ⟨hs, hu⟩)
    · exact ⟨hs, Or.inl ht⟩
    · exact ⟨hs, Or.inr hu⟩

/-
**演習 4.5**　`ext x` の後，逆像と合併の定義を展開すると，両辺は同じ命題になります．
-/

example {α β : Type*} (f : α → β) (u v : Set β) :
    f ⁻¹' (u ∪ v) = f ⁻¹' u ∪ f ⁻¹' v := by
  ext x
  simp only [Set.mem_preimage, Set.mem_union]

/-
Mathlib には，この定理が `Set.preimage_union` として用意されています．

**演習 4.6**　証明できるのは 1 つ目の主張です．
`x = 0` かどうかで場合分けします．
-/

example (x : ℝ) : x / x = 1 ∨ x = 0 := by
  by_cases hx : x = 0
  · right
    exact hx
  · left
    exact div_self hx

/-
2 つ目の主張 `x / x = 1` は，`x = 0` のときに成り立ちません．
Mathlib では `0 / 0 = 0` だからです．
仮定 `hx : x ≠ 0` を加えれば，`div_self hx` で証明できます．
-/

example (x : ℝ) (hx : x ≠ 0) : x / x = 1 :=
  div_self hx

/-
**演習 4.7**　1 つ目は両辺が同じ形をした不等式なので，`gcongr` が使えます．
2 つ目は式の符号についての主張なので，`positivity` が使えます．
-/

example (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) : a ^ 3 ≤ b ^ 3 := by
  gcongr

example (x : ℝ) : 0 ≤ x ^ 4 + x ^ 2 := by
  positivity

/-
**演習 4.8**　`Tendsto.const_mul` を使います．
演習 3.7 では，$c = 0$ の場合分けと $\varepsilon / |c|$ の選択が必要でした．
Mathlib の定理を使うと，それらはすべて定理の中に隠れます．
-/

example (s : ℕ → ℝ) (a c : ℝ) (hs : Tendsto s atTop (𝓝 a)) :
    Tendsto (fun n => c * s n) atTop (𝓝 (c * a)) :=
  hs.const_mul c

end Chapter04.Answers
