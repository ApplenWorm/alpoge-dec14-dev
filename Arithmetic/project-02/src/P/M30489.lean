import P.M60689

noncomputable section
namespace w439130.v240138.w105062
open w563048.V IsLocalRing Polynomial IntermediateField Module w235297
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [w523590 K L]
  {W : ValuationSubring K} [H : v479324 W] {f x y z : L} {U U' : ValuationSubring L} {b b' : v782116 L W} {V : v005280 L W}
  {m : ℕ} {Q : Fin m → v921748 K L} (ν : w984841 W f Q)

theorem w736695 (hf : Transcendental K f) : w037300 W f⁻¹ = w037300 W f := (H.h.closure K L W H.rat f hf).2.2.1

theorem w360522 (T : ν.w021741) : ∃ ν' : w984841 W f⁻¹ Q, ν'.N = ν.N ∧ ν'.w538610 = ν.w538610 ∧ ν'.w021741 := by
  obtain ⟨ν', h1, h2⟩ := (H.h.exact K L W H.rat f m Q ν).2.2.2
  have u {V : v005280 L W} (hV : V ∈ w037300 W f) : V.v040221 f ≠ 0 := by simpa using w114687 hV 0
  refine ⟨ν', h1, h2, fun b s => ?_, fun b hb => ?_⟩
  · rw [h1, h2] at s
    have hb : b.1 ∈ w037300 W f := s.elim (ν.on b) fun ⟨j, e⟩ => e ▸ ν.w256846 j
    obtain ⟨a, a1, o⟩ := T.1 b s
    refine ⟨a⁻¹, by simp [a1], ?_⟩
    lift a to W using (W.valuation_le_one_iff _).1 a1.le
    have a0 : residue W a ≠ 0 := by rw [Ne, residue_eq_zero_iff, W.valuation_lt_one_iff, a1]; exact lt_irrefl _
    have a2 := b.2.2.2 _ a0
    have a3 : algebraMap _ b.1.v760515 (residue W a) ≠ 0 := by simpa using a0
    have w560602 := b.1.w341591.1 (b.1.w369072 a ▸ a3)
    rw [w801061 hb.1] at o
    have f1 := (b.2.1.map_eq_of_sub_lt ((w861821 o).2.2.trans_eq a2.symm)).trans a2
    rw [map_inv₀, b.1.w286203 (w736695 (W := W) ν.tr ▸ hb :).1 (v171196.1 (by simp [w560602])), b.1.w675989 w560602,
      b.1.w675989 (b.1.w341591.1 (u hb)), b.1.w369072, inv_sub_inv (u hb) a3, ← o]
    exact w956631 (by rw [map_div₀, map_mul, f1, a2, mul_one, div_one, Valuation.map_sub_swap])
  · rw [w736695 ν.tr] at hb
    rw [b.1.w675989 (b.1.w341591.1 (u hb)), ← zpow_neg_one, v921748.w674486, neg_one_mul, abs_neg]
    exact T.2 b hb

variable {d : Derivation K L L} {C : w385141 K L}

theorem w211147 (T : ν.w021741) (hd : d ≠ 0) (hC : w714403 d C) (hU : w652623 W U) (s : ∀ x, ¬ w492574 K U x) :
    ∃ l, v893965 ν d C (v807956 W f U) l := by
  rcases U.mem_or_inv_mem f with hr | hr
  · obtain ⟨b, z, a, G, h, c, e⟩ := w126647 ν T hU (s _) hr
    exact ⟨_, e ▸ w000811 ν c T hd hC⟩
  · obtain ⟨ν', h1, h2, T'⟩ := w360522 ν T
    obtain ⟨b, z, a, G, h, c, e⟩ := w126647 ν' T' hU (s _) hr
    obtain ⟨g1, g2, w731638⟩ := w000811 ν' c T' hd hC
    rw [e, w825748 ν.tr hU] at g2 w731638
    refine ⟨_, g1, fun P i => g2 P ((w825748 ν.tr (w667199 W P)).trans i), fun b' hb i => ?_⟩
    rw [← h1, ← h2]
    exact w731638 b' (w736695 (W := W) ν.tr ▸ hb :) ((w825748 ν.tr (w324472 b')).trans i)

def w252150 (V : v005280 L W) (b : v782116 L W) : w385141 (ResidueField W) V.v760515 := if h : b.1 = V then v749107 (h ▸ b.2) else 0

theorem w117274 : w252150 b.1 b' b.2 = if b' = b then 1 else 0 := by
  obtain ⟨V, P⟩ := b
  obtain ⟨V', P'⟩ := b'
  rcases eq_or_ne V' V with rfl | n
  · simp [w252150, Finsupp.single_apply]
  · simp [w252150, n]

theorem w409357 : (w252150 V b).degree = if b.1 = V then 1 else 0 := by
  rw [w252150]; split_ifs <;> simp

theorem w758891 (T : ν.w021741) (hd : d ≠ 0) (hC : w714403 d C) : ∃ c : w590459 W f,
    c.D = C + ∑ j, v749107 (Q j) + w269440 K (d f) ∧ ∀ V ∈ w037300 W f, (c.E V).degree = 2 * V.g - 2 + ν.w156835 V := by
  have (V : v005280 L W) : ∃ δ E, V ∈ w037300 W f → w132905 d f V δ ∧ w714403 δ E := by
    by_cases hV : V ∈ w037300 W f
    · obtain ⟨δ, -, D⟩ := w248158 hd hV
      exact ⟨δ, _, fun _ => ⟨D, (w636393 D.1).choose_spec⟩⟩
    · exact ⟨0, 0, fun i => (hV i).elim⟩
  choose δ E hE using this
  have g (U) (hU : w652623 W U) (s) := Classical.epsilon_spec (w211147 ν T hd hC hU s)
  refine ⟨⟨fun O => Classical.epsilon (fun l => v893965 ν d C O l) / d f, _,
    fun V => E V + ∑ b ∈ ν.N, w252150 V b + ∑ j, w252150 V (ν.w538610 j),
    fun b hb => (g _ (w324472 b) (w675929 b)).v791575 ν hd hb rfl, fun P => ?_, fun b hb => ?_⟩,
    rfl, fun V hV => ?_⟩
  · have k := g _ (w667199 W P) (w997696 W P)
    rw [w620740 _ k.ne (w823926 hd ν.tr), k.w630204 P rfl, Finsupp.add_apply, w042603]; ring
  · refine Eq.trans ?_ (congrArg Neg.neg ((g _ (w324472 b) (w675929 b)).closed b hb rfl f _ (hE _ hb).1).2).symm
    simp only [Finsupp.add_apply, Finsupp.finsetSum_apply, w117274, (hE _ hb).2 b.2, Finset.sum_ite_eq']
    ring
  · simp only [map_add, map_sum, w409357, ((hE V hV).2.v599583 (hE V hV).1.1).v957260.1, Finset.sum_boole, add_assoc]
    rfl

end w439130.v240138.w105062

namespace w439130.v240138
open w235297 w105062

theorem w877917 (h : w005304) : w874488 := by
  intro K L _ _ _ _ _ _ W hW f m Q ν T d C hd hC
  have := v627290 L h.tow728756 hW
  exact ⟨w360522 ν T, w758891 ν T hd hC, fun k η hη U hU s hr => w101965 ν T hd hC hη hU s hr⟩

end w439130.v240138
