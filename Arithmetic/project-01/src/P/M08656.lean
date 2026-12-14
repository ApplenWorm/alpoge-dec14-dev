import P.M90278
import P.M37635
import P.M38616
import P.M96297

namespace w595962

open w242173.K Matrix w807688 w823596.w686899 IntermediateField v587365

variable [Primcodable w340002] [w064767] {α : Type} [Primcodable α] {g k m q d : α → ℕ} {β : α → w340002}
  {C : α → List ℕ} {W V F : α → List (List w340002)} {ν O : α → List w340002}

attribute [local irreducible] Computable in
private theorem w893615 : ComputablePred fun z : ((ℕ × ℕ × ℕ) × List (List w340002)) × w340002 =>
    z.1.1.2.2 ≠ 0 ∧ 8 ∣ z.1.1.2.1 ∧ z.1.1.2.1 ∣ z.1.1.2.2 ∧
      w696800 z.2 (g := z.1.1.1) (N := z.1.1.2.1) (M := z.1.1.2.2) (s := z.1.1.2.1 * z.1.1.2.2) fun l b =>
        (z.1.2.getD (w865754 l) []).getD (w865754 b) 0 := by
  obtain ⟨D, T, hD, hT, h⟩ := w637779
  obtain ⟨e, he⟩ := w217432.w001768 w064767.add w064767.mul
  let y (x : (ℕ × ℕ × ℕ) × List (List w340002)) : List w340002 := (List.range (x.1.2.2 ^ x.1.1 * x.1.2.2 ^ x.1.1)).map fun j =>
    (x.2.getD (v325453 (x.1.2.1 * x.1.2.2) x.1.1 (w744872 x.1.2.2 x.1.1 j) (w625787 x.1.2.2 x.1.1 j)) []).getD 0 0
  have hy : Computable y := by
    unfold y v325453 w744872 w625787
    fun_prop
  have root : ComputablePred fun z : ((ℕ × ℕ × ℕ) × List (List w340002)) × w340002 => z.2 ^ (2 * z.1.1.2.2 ^ 2) = 1 ∧
      ∀ d ∈ List.range (2 * z.1.1.2.2 ^ 2), z.2 ^ d = 1 → d = 0 :=
    w912576 (w432057 (by fun_prop) (.const 1)) (w409585 (w377136 (w432057 (by fun_prop) (.const 1)) (w432057 .snd (.const 0))) (by fun_prop))
  have null := w536098 (w442744.w668301 he) (g := fun z : ((ℕ × ℕ × ℕ) × List (List w340002)) × w340002 =>
    (((z.2, z.1.1.1, z.1.1.2.2), D (z.1.1.1 + z.1.1.2.2), T (z.1.1.1 + z.1.1.2.2)), y z.1)) (by fun_prop)
  have rule : ComputablePred fun x : ((ℕ × ℕ × ℕ) × List (List w340002)) × w340002 =>
      ∀ L ∈ List.range ((x.1.1.2.1 * x.1.1.2.2) ^ x.1.1.1 * (x.1.1.2.1 * x.1.1.2.2) ^ x.1.1.1),
        ∀ B ∈ List.range (x.1.1.2.1 ^ x.1.1.1 * x.1.1.2.1 ^ x.1.1.1),
          w930221 x.1.1.1 x.1.1.2.1 x.1.1.2.2 x.2 (fun L B => (x.1.2.getD L []).getD B 0) L B := by
    refine w409585 ?_ (by fun_prop)
    refine w409585 ?_ (by fun_prop)
    exact w769025
  have c₁ : Computable fun x : ((ℕ × ℕ × ℕ) × List (List w340002)) × w340002 => x.1.1.2.1 := by fun_prop
  have c₂ : Computable fun x : ((ℕ × ℕ × ℕ) × List (List w340002)) × w340002 => x.1.1.2.2 := by fun_prop
  refine (w912576 (w432057 c₂ (.const 0)).not (w912576 (w754871 (.const 8) c₁) (w912576 (w754871 c₁ c₂) (w912576 root (w912576 null rule))))).of_eq
    fun ⟨⟨⟨g, N, M⟩, w⟩, ζ⟩ => and_congr_right fun M₀ => and_congr_right fun w376869 => and_congr_right fun hM => ?_
  have := NeZero.mk M₀
  have pos : 0 < 2 * M ^ 2 := Nat.mul_pos two_pos (pow_pos (Nat.pos_of_ne_zero M₀) 2)
  have key := fun e z => h g N M (fun L B => (w.getD L []).getD B 0) (fun j => (y ((g, N, M), w)).getD j 0) ζ e M₀ w376869 hM z
    fun j l => by simp [y, l]
  simp only [List.mem_range]
  refine ⟨fun ⟨k, p⟩ => ?_, fun ⟨e, Ω, κ, z, p⟩ => ⟨?_, (key e z).1 ⟨Ω, κ, p⟩⟩⟩
  · obtain ⟨e, z⟩ := v219035.1 (.mk_of_lt ζ pos k.1 fun d a b c => a.ne' (k.2 d b c))
    obtain ⟨Ω, κ, p⟩ := (key e z).2 p
    exact ⟨e, Ω, κ, z, p⟩
  · have k := v219035.2 ⟨e, z⟩
    exact ⟨k.pow_eq_one, fun d a b => Nat.eq_zero_of_dvd_of_lt (k.dvd_of_pow_eq_one d b) a⟩

theorem w460912 (hg : Computable g) (hk : Computable k) (hq : Computable q) (hd : Computable d)
    (hβ : Computable β) (hC : Computable C) (hW : Computable W) : ComputablePred fun a => k a ≠ 0 ∧
      (w159529 (g a) (k a) (m a) (C a) (W a) (ν a) (V a) (O a) (F a)).w514595 (β a) (q a) (d a) := by
  have x := w208093 (w377136 (w681831 (hg.comp .fst) (hk.comp .fst) .snd (hq.comp .fst))
    (w132371 .snd (hC.comp .fst))) (w103860 hg hk)
  refine (w912576 (w754871 (mul (mul hq hq) (v038148 hd)) hk) (w912576 x (w536098 w893615
    (v908891 (v908891 (v908891 hg (v908891 (mul (const 16) hk) (w486935 hg hk))) hW) hβ)))).of_eq fun a => ?_
  simp only [← w303307 (v813612 _ _), ← w147086]
  exact ⟨fun ⟨p₁, p₂, p₃, _, _, p₄⟩ => ⟨fun e => p₃ (by simp [w019135, e]), p₁, p₂, p₄⟩, fun ⟨k₀, h⟩ =>
    ⟨h.dvd, h.exponent, by simp [w019135, w100696, k₀], by omega, dvd_mul_right _ _, h.table⟩⟩

end w595962
