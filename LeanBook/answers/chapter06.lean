/-
Copyright (c) 2026 Sho Sonoda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sho Sonoda
-/
/-
# 第 6 章　演習問題の解答

第 6 章「Lean の仕組み」の演習問題の解答例です．

**演習 6.1**　`set_option pp.all true in` を `#check` の前に置きます．
-/
import LeanBook.basic.chapter06

namespace Chapter06.Answers

set_option pp.all true in
/-- info: fun (n : Nat) (x : Real) ↦
  @HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@Nat.cast.{0} Real Real.instNatCast n)
    x : (n : Nat) → (x : Real) → Real -/
#guard_msgs in
#check fun (n : ℕ) (x : ℝ) => n * x

/-
出力の中の `@Nat.cast.{0} Real Real.instNatCast n` が，エラボレータが挿入した型強制です．
`n : ℕ` を実数に変換してから，実数どうしの掛け算をしています．
通常の表示では，この部分が `↑n` と表示されます．

**演習 6.2**　`rfl` で証明できるのは 1 つ目です．
`double n` は定義を展開すると `n + n` になるので，両辺は定義によって等しくなります．
2 つ目の `2 * n` は，`n` が変数のままでは `n + n` に計算されません．
こちらは定理を使って証明します．
-/

example (n : ℕ) : double n = n + n :=
  rfl

example (n : ℕ) : double n = 2 * n := by
  unfold double
  omega

/-
**演習 6.3**　`#print axioms` の出力は次のとおりです．
-/

/-- info: 'Chapter06.ex₁' does not depend on any axioms -/
#guard_msgs in
#print axioms ex₁
/-- info: 'Chapter06.ex₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ex₂
/-- info: 'Chapter06.ex₃' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ex₃

/-
`ex₁` は連言の導入だけで証明されているので，公理に依存しません．
`ex₂` は二重否定の除去で，証明に `by_contra` を使っています．
`by_contra` は古典論理の原理なので，公理に依存します．
`ex₃` は実数についての定理です．
実数の構成そのものが 3 つの公理を使っているので，簡単な等式であっても 3 つすべてに依存します．

**演習 6.4**　`sorry` を含む定理の出力には `sorryAx` が現れます．
その定理を使った別の定理の出力にも，`sorryAx` が現れます．
-/

theorem lemma_with_sorry (n : ℕ) : n + 0 = n :=
  sorry

theorem uses_lemma (n : ℕ) : n + 0 + 1 = n + 1 := by
  rw [lemma_with_sorry]

/-- info: 'Chapter06.Answers.lemma_with_sorry' depends on axioms: [sorryAx] -/
#guard_msgs in
#print axioms lemma_with_sorry
/-- info: 'Chapter06.Answers.uses_lemma' depends on axioms: [sorryAx] -/
#guard_msgs in
#print axioms uses_lemma

/-
`uses_lemma` の証明そのものには `sorry` が書かれていません．
それでも，使っている補題に `sorry` があるので，出力に `sorryAx` が現れます．

**演習 6.5**　誤りのないファイルに対しては，どちらのコマンドも何も出力しません．
誤りを入れると，`lake lean` は人間が読む形のエラーメッセージを出力します．
`lake env lean --json` は，同じ内容を 1 行に 1 件の JSON として出力します．
JSON には，重大度（`severity`），位置（`pos`），メッセージ（`data`）が含まれます．

**演習 6.6**　仮定 `h₁ : x < 0` と `h₂ : 0 < x` は，同時には成り立ちません．
この 2 つを満たす実数 `x` は存在しないので，定理 `suspicious` を適用できる場面はありません．
仮定が矛盾しているので，結論は `x = 42` でなくても，どんな命題でも証明できます．
-/

example (x : ℝ) (h₁ : x < 0) (h₂ : 0 < x) : x = 1000 := by
  linarith

end Chapter06.Answers
