/-
Copyright (c) 2026 Sho Sonoda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sho Sonoda
-/
/-
# 第 10 章　演習問題の解答

第 10 章「集合と位相」の演習問題の解答例です．

**演習 10.1**　$g(f(x)) = g(f(y))$ を仮定します．
$g$ が単射なので $f(x) = f(y)$，$f$ が単射なので $x = y$ です．
-/
import LeanBook.practice.chapter10

namespace Chapter10.Answers

open Filter Topology

example {α β γ : Type*} {f : α → β} {g : β → γ}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (g ∘ f) := by
  intro x y h
  apply hf
  apply hg
  exact h

/-
**演習 10.2**　全射であると仮定します．
列 `fun n => f n n + 1` は，ある `a` について `f a` に等しくなります．
この等式を `a` 番目の値で比べると，`f a a = f a a + 1` となり，矛盾します．
-/

example (f : ℕ → (ℕ → ℕ)) : ¬ Function.Surjective f := by
  intro hf
  obtain ⟨a, ha⟩ := hf (fun n => f n n + 1)
  have h : f a a = f a a + 1 := congrFun ha a
  omega

/-
**演習 10.3**　`Metric.tendsto_atTop` で $\varepsilon$-$N$ 論法に直します．
定数列では，$N = 0$ で足ります．
-/

example (a : ℝ) : Tendsto (fun _ : ℕ => a) atTop (𝓝 a) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  use 0
  intro n _
  simpa using hε

example (a : ℝ) : Tendsto (fun _ : ℕ => a) atTop (𝓝 a) :=
  tendsto_const_nhds

/-
**演習 10.4**　$|(3y - 2) - (3x - 2)| = 3|y - x|$ なので，$\delta = \varepsilon / 3$ とします．
-/

example : Continuous (fun x : ℝ => 3 * x - 2) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε / 3, by positivity, ?_⟩
  intro y hy
  rw [Real.dist_eq] at hy ⊢
  have h : 3 * y - 2 - (3 * x - 2) = 3 * (y - x) := by ring
  rw [h, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  linarith

/-
**演習 10.5**　命名規則から，名前は `IsClosed.union` と推測できます．
-/

example {X : Type*} [TopologicalSpace X] (s t : Set X) (hs : IsClosed s) (ht : IsClosed t) :
    IsClosed (s ∪ t) :=
  hs.union ht

/-
**演習 10.6**　閉区間はコンパクトで，コンパクト集合の連続写像による像はコンパクトです．
コンパクト集合は有界です．
-/

example (f : ℝ → ℝ) (hf : Continuous f) : Bornology.IsBounded (f '' Set.Icc 0 1) :=
  (isCompact_Icc.image hf).isBounded

/-
**演習 10.7**　最後の行 `exact himg.isClosed` でエラーになります．

```text title="エラー"
failed to synthesize instance of type class
  T2Space Y
```

`IsCompact.isClosed` は，「Hausdorff 空間のコンパクト集合は閉集合である」という定理です．
この定理が `[T2Space Y]` を必要とするので，仮定を取り除くと，インスタンスが見つからなくなります．
Hausdorff 性は，証明の中で，この 1 か所だけで使われています．
-/

end Chapter10.Answers
