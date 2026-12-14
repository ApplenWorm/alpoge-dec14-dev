import P.M20937
import P.M47845
import P.M57893

set_option autoImplicit false
noncomputable section
namespace w581521.N.w587045
open Matrix Complex Filter Topology w581521.w063846 w581521.L
open w581521.N.w939031 (w041377 w911169 w345340 G w006941 w168052 w016149 w667625 w373055 w203867 w002695)
variable {D : w063846} {U : w508236 D.n} {x₀ x y : w295602 D.n ℝ} {Q : w427199 D.n ℝ}

theorem w760841 (h : D.w496948 U x₀) : ∀ z ∈ w398963 U, ad D.L ℝ x₀ *ᵥ z ∈ w398963 U := fun _ hz =>
  (w934931 (W := (w398963 U).comap (ad D.L ℝ x₀).mulVecLin)).2 h.2.2 hz
theorem w084595 (h : D.w496948 U x₀) {s : w295602 D.n ℝ} (hs : s ∈ w398963 U) : ∀ z ∈ w398963 U, ad D.L ℝ s *ᵥ z ∈ w398963 U := fun _ hz =>
  (w934931 (W := (w398963 U).comap (ad D.L ℝ s).mulVecLin)).2 (fun u hu => by
    show ad D.L ℝ s *ᵥ w729349 u ∈ w398963 U
    rw [w605519]
    exact neg_mem ((w934931 (W := (w398963 U).comap (ad D.L ℝ (w729349 u)).mulVecLin)).2 (fun v w573381 =>
      show ad D.L ℝ (w729349 u) *ᵥ w729349 v ∈ w398963 U from w412362 (L := D.L) u v ▸ w663332 (h.2.1 u hu v w573381)) hs)) hz
theorem w318149 {z : w295602 D.n ℝ} (h : z ∈ w398963 U) : v337716 z ∈ v015092 U :=
  w101330.2 fun φ => w990276.1 h (φ ∘ₗ (ofRealAm.toLinearMap.restrictScalars ℚ))

theorem proj (h : D.w496948 U x₀) : ∃ Q : w427199 D.n ℝ, (∀ z, Q *ᵥ z = 0 ↔ z ∈ w398963 U) ∧
    ∀ s, (∀ z ∈ w398963 U, ad D.L ℝ s *ᵥ z ∈ w398963 U) → Q * ad D.L ℝ s = ad D.L ℝ s * Q := by
  obtain ⟨W, hW, hc⟩ : ∃ W : Submodule ℝ (w295602 D.n ℝ), (∀ w, w ∈ W ↔ ∀ z ∈ w398963 U, z ⬝ᵥ w825663 D.L ℝ *ᵥ w = 0) ∧
      (Disjoint (w398963 U) W → IsCompl (w398963 U) W) :=
    ⟨(toBilin' (w825663 D.L ℝ)).orthogonal (w398963 U), fun w => forall₂_congr fun z _ => by
      rw [← toBilin'_apply'], (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint fun a b e => by
        rwa [toBilin'_apply', w198395, ← toBilin'_apply'] at e).2⟩
  have d : ∀ w ∈ w398963 U, w ∈ W → w = 0 := fun w a b => by_contra fun n => by
    have p := (w019269.w241452 h.1).2.dotProduct_mulVec_pos n
    rw [star_trivial, neg_mulVec, ← mulVec_mulVec, dotProduct_neg, w198395, (hW w).1 b _ (by
      rw [add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec]
      exact add_mem a (Submodule.smul_mem _ _ (w760841 h _ (w760841 h _ a)))), neg_zero] at p
    exact lt_irrefl _ p
  choose a a1 b w747348 e using fun i => Submodule.mem_sup.1
    ((hc (Submodule.disjoint_def.2 d)).sup_eq_top.ge (Submodule.mem_top (x := Pi.single i (1 : ℝ))))
  have q : ∀ z, (of b)ᵀ *ᵥ z ∈ W ∧ z - (of b)ᵀ *ᵥ z ∈ w398963 U := fun z => by
    have : (of b)ᵀ *ᵥ z = ∑ i, z i • b i := by rw [mulVec_transpose, vecMul_eq_sum]; rfl
    rw [this]
    refine ⟨sum_mem fun i _ => W.smul_mem _ (w747348 i), ?_⟩
    nth_rewrite 1 [pi_eq_sum_univ' z]
    rw [← Finset.sum_sub_distrib]
    exact sum_mem fun i _ => by rw [← smul_sub, ← e, add_sub_cancel_right]; exact Submodule.smul_mem _ _ (a1 i)
  generalize (of b)ᵀ = Q at q
  refine ⟨Q, fun z => ⟨fun e => by simpa only [e, sub_zero] using (q z).2, fun hz =>
    d _ (sub_sub_cancel z (Q *ᵥ z) ▸ sub_mem hz (q z).2) (q z).1⟩, fun s hs => mulVec_injective (funext fun z => ?_)⟩
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  refine sub_eq_zero.1 (d _ ?_ (sub_mem (q _).1 ((hW _).2 fun u hu => ?_)))
  · have := sub_mem (hs _ (q z).2) (q (ad D.L ℝ s *ᵥ z)).2
    rwa [mulVec_sub, sub_sub_sub_cancel_left] at this
  · exact neg_eq_zero.1 ((w519622 s u _).symm.trans ((hW _).1 (q z).1 _ (hs u hu)))

theorem v888293 {s : w295602 D.n ℝ} (h : Q * ad D.L ℝ s = ad D.L ℝ s * Q) : Commute (Q.map ofReal) (D.w046811 s) := by
  rw [w046811, w108612]
  exact (Matrix.map_mul (f := ofRealHom)).symm.trans (h ▸ Matrix.map_mul (f := ofRealHom))

def w161820 (Q : w427199 D.n ℝ) (x : w295602 D.n ℝ) (g : w427199 D.n ℂ) : Prop :=
  Commute (Q.map ofReal) g ∧ Q.map ofReal *ᵥ g *ᵥ v337716 x = Q.map ofReal *ᵥ v337716 x
theorem w161820.mul {g g' : w427199 D.n ℂ} (h : w161820 Q x g) (h' : w161820 Q x g') : w161820 Q x (g * g') := ⟨h.1.mul_right h'.1, by
  rw [← mulVec_mulVec, mulVec_mulVec _ _ g, h.1, ← mulVec_mulVec, h'.2, mulVec_mulVec, ← h.1, ← mulVec_mulVec, h.2]⟩
theorem w206052 (h : D.w496948 U x₀) (w087246 : ∀ z, Q *ᵥ z = 0 ↔ z ∈ w398963 U)
    (w105579 : ∀ s, (∀ z ∈ w398963 U, ad D.L ℝ s *ᵥ z ∈ w398963 U) → Q * ad D.L ℝ s = ad D.L ℝ s * Q)
    (hx : Commute (Q.map ofReal) (D.w046811 x)) {Z : w295602 D.n ℂ} (w512847 : Z ∈ v015092 U) : w161820 Q x (D.e2 Z) := by
  have h1 : Commute (Q.map ofReal) (ad D.L ℂ Z) ∧ Q.map ofReal *ᵥ Z = 0 := by
    induction w512847 using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨u, hu, rfl⟩ := hz
      exact ⟨v888293 (w105579 _ (w084595 h (w663332 hu))), (w801708 _ _).symm.trans (by
        rw [(w087246 _).2 (w663332 hu)]; exact funext fun _ => ofReal_zero)⟩
    | zero => exact ⟨by rw [w611040]; exact Commute.zero_right _, mulVec_zero _⟩
    | add a b _ _ ha hb => exact ⟨by rw [w512220]; exact ha.1.add_right hb.1, by rw [mulVec_add, ha.2, hb.2, add_zero]⟩
    | smul t a _ ha => exact ⟨by rw [w758509]; exact ha.1.smul_right t, by rw [mulVec_smul, ha.2, smul_zero]⟩
  have h2 : Q.map ofReal *ᵥ ad D.L ℂ Z *ᵥ v337716 x = 0 := by
    rw [w605519, mulVec_neg, mulVec_mulVec, show Q.map ofReal * ad D.L ℂ (v337716 x) = _ from hx, ← mulVec_mulVec, h1.2,
      mulVec_zero, neg_zero]
  refine ⟨((Commute.one_right _).add_right h1.1).add_right ((h1.1.pow_right 2).smul_right _), ?_⟩
  rw [e2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, mulVec_add, mulVec_add, h2, mulVec_smul,
    mulVec_mulVec, h1.1, ← mulVec_mulVec, h2, mulVec_zero, smul_zero, add_zero, add_zero]

theorem w677356 (h : x ∈ D.X) : D.w046811 x * D.v132842 x = I • D.v132842 x ∧ D.v132842 x * D.w046811 x = I • D.v132842 x := by
  have h3 : D.w046811 x ^ 3 = -D.w046811 x := w019269.w778835 h
  have c : Commute (D.w046811 x) (D.v132842 x) :=
    ((((Commute.refl _).smul_right I).add_right ((Commute.refl _).pow_right 2)).smul_right _).neg_right
  rw [← c, and_self_iff, v132842]
  generalize D.w046811 x = A at h3
  rw [mul_neg, mul_smul_comm, mul_add, mul_smul_comm, ← pow_succ', h3, ← sq, smul_neg, smul_comm I, smul_add I,
    smul_smul I, I_mul_I, neg_one_smul, add_comm]

theorem w341588 (w109143 : w781405) (hx : x ∈ D.X) (h : Commute (Q.map ofReal) (D.w046811 x)) {g : w427199 D.n ℂ} (h1 : v298013 D g)
    (h2 : w161820 Q x g) (t : w165337 D g x y) : Q *ᵥ (y - x) = 0 := by
  have k : D.w746031 (Q.map ofReal) x := by
    have a : Commute (Q.map ofReal) (D.pm x) := ((h.smul_right I).sub_right (h.pow_right 2)).smul_right _
    have b : Commute (Q.map ofReal) (D.v132842 x) := (((h.smul_right I).add_right (h.pow_right 2)).smul_right _).neg_right
    have a' : D.pm x * D.pm x = D.pm x := w019269.w638569 (w019269.w778835 hx)
    have b' : D.v132842 x * D.v132842 x = D.v132842 x := w019269.w127223 (w677356 hx).2
    exact ⟨by rw [← a, mul_assoc, mul_sub, mul_one, a', sub_self, mul_zero],
      by rw [mul_assoc, b, ← mul_assoc, sub_mul, one_mul, b', sub_self, zero_mul]⟩
  have c := ((w109143 D).2.2 y t.1).2.2.1 Q (((((w109143 D).2.2 x hx).2.2.2 g y h1 t).2.2 _).2 (by
    rwa [mul_assoc, h2.1, nonsing_inv_mul_cancel_left _ _ h1.1]))
  have e : D.w046811 y *ᵥ (v337716 y - g *ᵥ v337716 x) = I • (v337716 y - g *ᵥ v337716 x) := by
    rw [← t.2, mulVec_mulVec, (w677356 t.1).1, smul_mulVec]
  have e1 : Q.map ofReal *ᵥ (v337716 y - g *ᵥ v337716 x) = v337716 (Q *ᵥ (y - x)) := by
    rw [mulVec_sub, h2.2, ← mulVec_sub, w801708]
    exact congrArg _ (funext fun i => (ofReal_sub _ _).symm)
  replace e := congrArg (Q.map ofReal *ᵥ ·) e
  beta_reduce at e
  rw [mulVec_mulVec, v888293 c, ← mulVec_mulVec, mulVec_smul, e1, w046811, w108612, ← w801708] at e
  generalize Q *ᵥ (y - x) = s at e
  exact funext fun i => by simpa [v337716] using (congrArg im (congrFun e i)).symm

theorem v774571 (a : D.w498032) (h : x ∈ D.X) (V : Submodule ℂ (w295602 D.n ℂ)) (hV : ∀ z, D.pm x *ᵥ w041377 a ℂ z ∈ V) :
    ∃ (k : ℕ) (ξ : Fin k → w295602 D.n ℂ) (l : w295602 D.n ℂ →ₗ[ℂ] (Fin a.m → ℂ) × (Fin k → ℂ)), a.m + k = Module.finrank ℂ V ∧
      (∀ i, ξ i ∈ V) ∧ (∀ p : (Fin a.m → ℂ) × (Fin k → ℂ), l (D.pm x *ᵥ w041377 a ℂ p.1 + ∑ i, p.2 i • ξ i) = p) ∧
      Set.InjOn l V := by
  let f := (D.pm x).mulVecLin ∘ₗ w041377 a ℂ
  obtain ⟨W, hW⟩ := f.range.exists_isCompl
  let b := Module.finBasis ℂ ↥(W ⊓ V)
  let T := f.coprod ((W ⊓ V).subtype ∘ₗ b.equivFun.symm.toLinearMap)
  have hT : ∀ p, T p = D.pm x *ᵥ w041377 a ℂ p.1 + ∑ i, p.2 i • (b i).1 := fun p => by simp [T, f]
  have w450000 : LinearMap.ker T = ⊥ := LinearMap.ker_eq_bot'.2 fun p e => by
    have e' : f p.1 + (b.equivFun.symm p.2).1 = 0 := e
    have z : f p.1 = 0 := Submodule.disjoint_def.1 hW.disjoint _ ⟨_, rfl⟩ (by
      rw [eq_neg_of_add_eq_zero_left e']
      exact neg_mem (b.equivFun.symm p.2).2.1)
    rw [z, zero_add] at e'
    exact Prod.ext (w939031.inj a h z) (b.equivFun.symm.map_eq_zero_iff.1 (Subtype.ext e'))
  obtain ⟨l, hl⟩ := T.exists_leftInverse_of_injective w450000
  have w592866 : LinearMap.range T = V := le_antisymm (by
    rintro _ ⟨p, rfl⟩
    exact add_mem (hV p.1) (b.equivFun.symm p.2).2.2) fun w e => by
    obtain ⟨_, ⟨z, rfl⟩, w', m, rfl⟩ := Submodule.mem_sup.1 (hW.sup_eq_top.ge (Submodule.mem_top (x := w)))
    exact ⟨(z, b.equivFun ⟨w', m, (V.add_mem_iff_right (hV z)).1 e⟩),
      congrArg (f z + ·.1) (b.equivFun.symm_apply_apply _)⟩
  have r := LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.1 w450000)
  rw [w592866, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun] at r
  refine ⟨_, fun i => (b i).1, l, r.symm, fun i => (b i).2.2, fun p => hT p ▸ LinearMap.congr_fun hl p,
    fun w m w' m' e => ?_⟩
  obtain ⟨p, rfl⟩ := w592866.ge m
  obtain ⟨p', rfl⟩ := w592866.ge m'
  exact congrArg T ((LinearMap.congr_fun hl p).symm.trans (e.trans (LinearMap.congr_fun hl p')))

theorem w727136 (ch : w722121) (w109143 : w781405) (w059429 : w943397) (w924829 : F.w311857) : w964983.w067304 := by
  intro D a U x₀ hn hN
  have h := hn.1
  obtain ⟨-, -, -, -, -, s1, s2, -⟩ := w924829 D U x₀ hn
  obtain ⟨Q, w087246, w105579⟩ := proj hn
  have w617143 : ∀ z, w041377 a ℂ z ∈ v015092 U := fun z => w911169 a z ▸ sum_mem fun j _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨_, hN j, funext fun i => by simp [v337716, w729349, w684624]⟩)
  have w020316 : ∀ Z ∈ v015092 U, D.w046811 x₀ *ᵥ Z ∈ v015092 U := fun Z w512847 =>
    (Submodule.span_le (p := (v015092 U).comap (D.w046811 x₀).mulVecLin)).2 (by
      rintro _ ⟨u, hu, rfl⟩
      show ad D.L ℂ (v337716 x₀) *ᵥ v337716 (w729349 u) ∈ v015092 U
      rw [w108612, ← w801708]
      exact w318149 (hn.2.2 u hu)) w512847
  obtain ⟨k, ξ, l, hk, w474137, hl, w281353⟩ := v774571 a h (D.slice U x₀) fun z => ⟨by
    rw [pm, smul_mulVec, sub_mulVec, smul_mulVec, sq, ← mulVec_mulVec]
    exact Submodule.smul_mem _ _ (sub_mem (Submodule.smul_mem _ _ (w020316 _ (w617143 z))) (w020316 _ (w020316 _ (w617143 z)))), _, rfl⟩
  have hξ : ∀ i, D.pm x₀ *ᵥ ξ i = ξ i := fun i => by
    obtain ⟨w, e⟩ := (w474137 i).2
    rw [← e, mulVecLin_apply, mulVec_mulVec, show D.pm x₀ * D.pm x₀ = D.pm x₀ from w019269.w638569 (w019269.w778835 h)]
  have c0 := v888293 (w105579 _ (w760841 hn))
  refine ⟨k, ξ, hk.trans s2, w474137, fun z x y hx t => ⟨t.1, ?_⟩, fun O hO => ?_⟩
  · have c := v888293 (w105579 x fun u hu => by
      rw [← sub_add_cancel x x₀, w512220, add_mulVec]
      exact add_mem (w084595 hn hx.2 u hu) (w760841 hn u hu))
    exact sub_add_sub_cancel y x x₀ ▸ add_mem ((w087246 _).1 (w341588 w109143 hx.1 c (w203867 a w109143 z)
      (w206052 hn w087246 w105579 c (w345340 a z ▸ w617143 z)) t)) hx.2
  obtain ⟨Φ, w079063, w976041, w322887⟩ := w059429 D x₀ h x₀ h
  obtain ⟨c1, c2⟩ := (ch D).1 x₀ h
  obtain ⟨-, n, -, c⟩ := (w109143 D).2.2 x₀ h
  have ev : ∀ᶠ p in 𝓝 0, ∃ y, w165337 D (G a ξ p) x₀ y ∧ D.co x₀ y = Φ (G a ξ p) :=
    ((w016149 a ξ).eventually (w322887 _ univ_mem)).mono fun p e =>
      let ⟨y, _, e'⟩ := e (w667625 a w109143 h hξ p)
      ⟨y, e'⟩
  rw [← w006941 a ξ] at w079063 w976041
  have S : HasStrictFDerivAt (fun p => l (Φ (G a ξ p))) 
      (ContinuousLinearEquiv.refl ℂ ((Fin a.m → ℂ) × (Fin k → ℂ))).toContinuousLinearMap 0 := by
    refine (l.toContinuousLinearMap.hasStrictFDerivAt.comp 0
      (w079063.hasStrictFDerivAt.comp 0 (w168052 a ξ 0).hasStrictFDerivAt)).congr_fderiv (ContinuousLinearMap.ext fun p => ?_)
    change l (fderiv ℂ Φ (G a ξ 0) (fderiv ℂ (F := w523590 D.n) (G a ξ) 0 p)) = p
    rw [w373055, w976041 _ rfl, mulVec_add, w002695 hξ, hl]
  obtain ⟨y, t, e⟩ := ev.self_of_nhds
  rw [w006941] at t
  rw [(c _ _ w019269.w069774 (w019269.w005828 h)).1 y t] at e
  have m := image_mem_map (m := fun p => l (Φ (G a ξ p))) (inter_mem hO ev)
  rw [S.map_nhds_eq_of_equiv, ← e] at m
  filter_upwards [(l.continuous_of_finiteDimensional.continuousAt.comp_continuousWithinAt
    ((c1 x₀ h).mono (show D.v460018 U x₀ ⊆ D.X from fun _ h => h.1))) m, self_mem_nhdsWithin] with x ⟨p, ⟨o, y, t, e⟩, f⟩ hx
  have w : y ∈ D.v460018 U x₀ := ⟨t.1, (w087246 _).1 (w341588 w109143 h c0 (w667625 a w109143 h hξ p) ((w206052 hn w087246 w105579 c0
    (w345340 a p.1 ▸ w617143 p.1)).mul (w206052 hn w087246 w105579 c0 (sum_mem fun i _ => Submodule.smul_mem _ _ (w474137 i).1))) t)⟩
  have := w281353 ((s1 y t.1).1 w) ((s1 x hx.1).1 hx) ((congrArg l e).trans f)
  exact ⟨p, o, (c _ _ ((w109143 D).1 _ (n _ (c2 x hx.1).1)) (c2 x hx.1).2.1).1 y (this ▸ (c2 y t.1).2.1) ▸ t⟩

end w581521.N.w587045
