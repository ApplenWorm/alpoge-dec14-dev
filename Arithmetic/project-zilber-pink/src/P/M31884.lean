import P.M30289
import P.M84421

set_option autoImplicit false
noncomputable section
namespace w581521.w926680.A
open Matrix w581521.L w581521.w240050.w620167
open W (w945785 w137743 w093127 v699051 w748115)
variable {D₀ D : w063846} {e e' f ω : w427199 D.n ℝ} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ}

variable (D) in
def v139598 (e : w427199 D.n ℝ) : Prop := w823596 D e ∧ e * e = e ∧ e ≠ 0 ∧ ∀ ω, w823596 D ω → ∃ c : ℝ, ω * e = c • e
lemma w382937 {a b : ℕ} {A B : Matrix (Fin a) (Fin b) ℝ} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B := Matrix.ext fun i j => by
  simpa using congrFun (h (Pi.single j 1)) i
lemma w564974 (a : w823596 D e) (b : w823596 D f) : w823596 D (e * f) := fun x => by rw [← mul_assoc, a, mul_assoc, b, mul_assoc]
lemma w079560 (a : w823596 D ω) : ωᵀ * w814766 D.L D.y₀ = w814766 D.L D.y₀ * ω := by
  have : Commute (w178655 D.L D.y₀) ω := (Commute.one_left ω).add_left (((show Commute _ ω from a D.y₀).pow_left 2).smul_left _)
  rw [w814766, mul_neg, neg_mul, ← mul_assoc, a.w825663, mul_assoc, mul_assoc, this.eq]
lemma w765029 (a : w823596 D ω) : ω ∈ Submodule.span ℝ (w093127 '' w137743 D) := by
  let b := Module.Basis.ofVectorSpace ℚ ℝ
  let s := Finset.univ.biUnion fun p : Fin D.n × Fin D.n => (b.repr (ω p.1 p.2)).support
  rw [show ω = ∑ k ∈ s, b k • w093127 (ω.map (b.coord k)) from Matrix.ext fun i j => by
    rw [Matrix.sum_apply, ← b.linearCombination_repr (ω i j), Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
      (Finset.subset_biUnion_of_mem (fun p : Fin D.n × Fin D.n => (b.repr (ω p.1 p.2)).support) (Finset.mem_univ (i, j))) _ (by simp)]
    exact Finset.sum_congr rfl fun k _ => (Rat.smul_def _ _).trans (mul_comm _ _)]
  refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, fun z => Matrix.ext fun i j => ?_, rfl⟩)
  have := congrArg (b.coord k) (congrFun (congrFun (a (w729349 z)) i) j)
  simp only [w691207, mul_apply, w343542, map_apply, mul_comm (ω _ _), ← Rat.smul_def, map_sum, map_smul, smul_eq_mul] at this
  simpa only [mul_apply, map_apply, mul_comm] using this.symm
lemma v139598.w358304 (a : v139598 D e) (b : v139598 D e') (n : e ≠ e') : e * e' = 0 := by
  obtain ⟨c, h⟩ := b.2.2.2 e a.1
  obtain ⟨c', h'⟩ := a.2.2.2 e' b.1
  have k : ∀ {e e' : w427199 D.n ℝ} {c : ℝ}, e * e = e → e * e' = c • e' → e * e' ≠ 0 → e * e' = e' := fun {e e' c} p q z => by
    have : c • (e * e') = c • e' := by rw [← mul_smul_comm, ← q, ← mul_assoc, p]
    exact smul_right_injective _ (fun o => z (by rw [q, o, zero_smul])) this
  exact by_contra fun z => n ((k b.2.1 h' (a.1.v473848 b.1 ▸ z)).symm.trans ((b.1.v473848 a.1).trans (k a.2.1 h z)))
lemma v139598.w361913 {r : ℕ} {f : Fin r → w427199 D.n ℝ} (a : ∀ i, v139598 D (f i)) (b : v139598 D e) :
    (∑ i, f i) * e = (Nat.card {i // f i = e} : ℝ) • e := by
  classical
  rw [Finset.sum_mul, Finset.sum_congr rfl (g := fun i => if f i = e then e else 0) fun i _ => by
    split_ifs with c; exacts [c ▸ (a i).2.1, (a i).w358304 b c], ← Finset.sum_filter, Finset.sum_const, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Nat.cast_smul_eq_nsmul]
lemma v989340 : ∀ k (f : w427199 D.n ℝ), f.rank = k → w823596 D f → f * f = f → f ∈ AddSubmonoid.closure {e | v139598 D e} := fun k => by
  induction k using Nat.strong_induction_on with | _ k ih =>
  intro f r a s
  by_cases z : f = 0
  · exact z ▸ zero_mem _
  by_cases p : ∀ ω, w823596 D ω → ∃ c : ℝ, ω * f = c • f
  · exact AddSubmonoid.subset_closure ⟨a, s, z, p⟩
  push Not at p
  obtain ⟨ω, w, p⟩ := p
  obtain ⟨c⟩ := w240553 (w396750 D.mem) (w079560 w)
  have m : ∀ t, w823596 D (c.E t) := fun t x => (c.w731930 c (φ := id) (fun t _ v h => by
    rw [mulVec_mulVec, ← w, ← mulVec_mulVec, h, mulVec_smul]; rfl) fun x => if x = t then 1 else 0).symm
  have q : ∀ t, c.E t * c.E t = c.E t := fun t => w382937 fun v => by rw [← mulVec_mulVec, c.w859079 (c.w335017 t v)]
  rw [show f = ∑ t ∈ c.s, c.E t * f from w382937 fun v => by simp only [sum_mulVec, ← mulVec_mulVec, c.w086473]]
  refine sum_mem fun t _ => ih _ (r ▸ Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne ?_ fun h => p t (w382937 fun v => ?_))) _ rfl
    (w564974 (m t) a) (by rw [mul_assoc, ← mul_assoc f, a.v473848 (m t), mul_assoc, s, ← mul_assoc, q])
  · rw [(m t).v473848 a, mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  obtain ⟨u, h⟩ := h.ge ⟨v, rfl⟩
  rw [smul_mulVec, ← mulVec_mulVec, ← show (c.E t * f) *ᵥ u = f *ᵥ v from h, ← mulVec_mulVec, c.w335017]
lemma w686778 (D : w063846) : ∃ (r : ℕ) (e : Fin r → w427199 D.n ℝ), (∀ i, v139598 D (e i)) ∧ ∑ i, e i = 1 ∧ ∀ i j, i ≠ j → e i * e j = 0 := by
  obtain ⟨l, p, s⟩ := AddSubmonoid.exists_list_of_mem_closure (v989340 (D := D) _ 1 rfl (fun x => by simp) (one_mul 1))
  have a : ∀ i, v139598 D (l.get i) := fun i => p _ (l.get_mem i)
  have s' : ∑ i, l.get i = 1 := by rw [← s, ← List.sum_ofFn, List.ofFn_get]
  refine ⟨_, l.get, a, s', fun i j n => (a i).w358304 (a j) fun h => n ?_⟩
  have := v139598.w361913 a (a j)
  rw [s', one_mul] at this
  exact congrArg Subtype.val ((Nat.card_eq_one_iff_unique.1 (Nat.cast_eq_one.1 (smul_left_injective ℝ (a j).2.2.1
    (this.symm.trans (one_smul ℝ _).symm)))).1.elim (⟨i, h⟩ : {i // l.get i = l.get j}) ⟨j, rfl⟩)
structure Sc (D₀ D : w063846) (π : Matrix (Fin D.n) (Fin D₀.n) ℝ) (e : w427199 D.n ℝ) (s : Matrix (Fin D₀.n) (Fin D.n) ℝ) : Prop where
  w603763 : π * s = e
  f670928 : e * π = π
  w302158 : s * e = s
  ad : ∀ u, ad D.L ℝ (π *ᵥ u) = π * ad D₀.L ℝ u * s
  pm : v139598 D₀ (s * π)
lemma v403300 {N X : ℕ} (b : w748115 D₀ D ι N X) (a : v139598 D e) (v : w295602 D.n ℝ) : ∃ u, (e * w343542 ι) *ᵥ u = e *ᵥ v :=
  (w934931 (W := (LinearMap.range (e * w343542 ι).mulVecLin).comap e.mulVecLin)).2
    (fun x hx => by
      induction b.2.2.2.2.2 hx using Submodule.span_induction with
      | mem x m =>
        obtain ⟨ω, x, w, rfl⟩ := m
        have w' : w823596 D (w343542 ω) := w823596.map (fun z => (w z).symm) (Rat.castHom ℝ)
        obtain ⟨c, k⟩ := a.2.2.2 _ w'
        refine ⟨c • w729349 x, ?_⟩
        rw [mulVecLin_apply, mulVecLin_apply, ← w506176, ← w506176, mulVec_mulVec _ e, a.1.v473848 w', k, mulVec_smul, smul_mulVec, mulVec_mulVec]
      | zero => exact (show w729349 0 = 0 from funext fun _ => Rat.cast_zero) ▸ zero_mem _
      | add x y _ _ p q => exact w969224 x y ▸ add_mem (p trivial) (q trivial)
      | smul c x _ p => exact (show w729349 (c • x) = (c : ℝ) • w729349 x from funext fun _ => Rat.cast_mul _ _) ▸
          Submodule.smul_mem _ _ (p trivial)) w889875
lemma w168638 {π κ : Matrix (Fin D.n) (Fin D₀.n) ℝ} (a : v139598 D e) (w592866 : ∀ v, ∃ u, π *ᵥ u = e *ᵥ v) (f670928 : e * π = π)
    (p1 : ∀ u, π * ad D₀.L ℝ u = ad D.L ℝ (κ *ᵥ u) * π) (p2 : ∀ u, ad D.L ℝ (π *ᵥ u) = e * ad D.L ℝ (κ *ᵥ u))
    (w223984 : κ *ᵥ D₀.y₀ ∈ w715738 D.L) (w456816 : π * w178655 D₀.L D₀.y₀ = w178655 D.L (κ *ᵥ D₀.y₀) * π) : ∃ s, Sc D₀ D π e s := by
  have u0 := (w084195 (R := ℝ) D₀.mem).isUnit
  have cn : ∀ {A B : Matrix (Fin D₀.n) (Fin D.n) ℝ}, w825663 D₀.L ℝ * A = w825663 D₀.L ℝ * B → A = B := fun k => by
    simpa only [nonsing_inv_mul_cancel_left _ _ u0] using congrArg ((w825663 D₀.L ℝ)⁻¹ * ·) k
  obtain ⟨s, hs⟩ : ∃ s : Matrix (Fin D₀.n) (Fin D.n) ℝ, w825663 D₀.L ℝ * s = πᵀ * w825663 D.L ℝ := ⟨_, mul_nonsing_inv_cancel_left _ _ u0⟩
  have s1 : ∀ u, s * ad D.L ℝ (κ *ᵥ u) = ad D₀.L ℝ u * s := fun u => cn (neg_injective (by
    rw [← Matrix.mul_assoc, hs, Matrix.mul_assoc, ← Matrix.mul_neg, ← w003932, ← Matrix.mul_assoc, ← transpose_mul, ← p1,
      transpose_mul, Matrix.mul_assoc, ← hs, ← Matrix.mul_assoc, w003932, Matrix.neg_mul, Matrix.mul_assoc]))
  have s2 : s * e = s := cn (by rw [← Matrix.mul_assoc, hs, Matrix.mul_assoc, ← a.1.w825663, ← Matrix.mul_assoc, ← transpose_mul, f670928])
  have ce : ∀ ω : w427199 D₀.n ℝ, w823596 D₀ ω → ∃ c : ℝ, π * (ω * s) = c • e := fun ω w => by
    obtain ⟨c, k⟩ := a.2.2.2 (π * (ω * s)) fun v => by
      obtain ⟨u, k⟩ := w592866 v
      have w456038 : e * ad D.L ℝ v = e * ad D.L ℝ (κ *ᵥ u) := by rw [← p2, k, a.1.ad]
      have w475049 : ad D.L ℝ v * π = π * ad D₀.L ℝ u := by rw [p1, ← f670928, ← Matrix.mul_assoc, ← Matrix.mul_assoc, a.1, a.1, w456038]
      have w303567 : s * ad D.L ℝ v = ad D₀.L ℝ u * s := by rw [← s1, ← s2, Matrix.mul_assoc, Matrix.mul_assoc, w456038]
      rw [← Matrix.mul_assoc, w475049, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, w303567, ← Matrix.mul_assoc ω, ← w, Matrix.mul_assoc]
    exact ⟨c, by rw [← k, Matrix.mul_assoc, Matrix.mul_assoc, s2]⟩
  obtain ⟨c, hc⟩ := ce 1 fun x => by simp
  rw [Matrix.one_mul] at hc
  have c0 : c ≠ 0 := fun z => a.2.2.1 (w382937 fun v => by
    have q : w814766 D₀.L D₀.y₀ * s = πᵀ * w814766 D.L (κ *ᵥ D₀.y₀) := by
      rw [w814766, w814766, ← w220697 D₀.mem, Matrix.neg_mul, Matrix.mul_assoc, hs, ← Matrix.mul_assoc, ← transpose_mul, ← w220697 w223984,
        Matrix.mul_neg, ← Matrix.mul_assoc, ← transpose_mul, w456816]
    have k : ∀ u w, u ⬝ᵥ w814766 D₀.L D₀.y₀ *ᵥ s *ᵥ w = (π *ᵥ u) ⬝ᵥ w814766 D.L (κ *ᵥ D₀.y₀) *ᵥ w := fun u w => by
      rw [mulVec_mulVec, q, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    have w617143 : ∀ w, s *ᵥ w = 0 := fun w => by_contra fun o => ((w396750 D₀.mem).dotProduct_mulVec_pos o).ne' ((k _ w).trans (by
      rw [star_trivial, mulVec_mulVec, hc, z, zero_smul, zero_mulVec, zero_dotProduct]))
    obtain ⟨u, r⟩ := w592866 v
    rw [← r, zero_mulVec]
    exact by_contra fun o => ((w396750 w223984).dotProduct_mulVec_pos o).ne' ((k u _).symm.trans (by rw [w617143, mulVec_zero, dotProduct_zero])))
  have w603763 : π * c⁻¹ • s = e := by rw [Matrix.mul_smul, hc, inv_smul_smul₀ c0]
  have c1 : w823596 D₀ (c⁻¹ • s * π) := fun u => by
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, p1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, s1]
  have c2 : c⁻¹ • s * π * (c⁻¹ • s * π) = c⁻¹ • s * π := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc π, w603763, f670928]
  refine ⟨c⁻¹ • s, w603763, f670928, by rw [Matrix.smul_mul, s2], fun u => by
    rw [p2, ← w603763, Matrix.mul_assoc, Matrix.smul_mul, s1, Matrix.mul_assoc, Matrix.mul_smul (ad _ _ _)], c1, c2, fun z => a.2.2.1 ?_,
    fun ω w => (ce ω w).elim fun d k => ⟨c⁻¹ * d, ?_⟩⟩
  · rw [← a.2.1, ← w603763, Matrix.mul_assoc, ← Matrix.mul_assoc _ π, z, Matrix.zero_mul, Matrix.mul_zero]
  · rw [← c2, ← mul_assoc, w.v473848 c1, c2, mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc ω, ← Matrix.mul_assoc π,
      Matrix.mul_smul ω, Matrix.mul_smul π, k, smul_smul, Matrix.smul_mul _ e, f670928, Matrix.mul_smul]
lemma w404988 {N X : ℕ} (b : w748115 D₀ D ι N X) (a : v139598 D e) : ∃ s, Sc D₀ D (e * w343542 ι) e s := by
  have h := w381899 (α := ι) ⟨b.2.2.1, b.2.2.2.1⟩
  have f670928 : e * (e * w343542 ι) = e * w343542 ι := by rw [← Matrix.mul_assoc, a.2.1]
  have p1 : ∀ u, e * w343542 ι * ad D₀.L ℝ u = ad D.L ℝ (w343542 ι *ᵥ u) * (e * w343542 ι) := fun u => by
    rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, ← a.1, Matrix.mul_assoc]
  have p2 : ∀ u, ad D.L ℝ ((e * w343542 ι) *ᵥ u) = e * ad D.L ℝ (w343542 ι *ᵥ u) := fun u => by rw [← mulVec_mulVec, a.1.ad]
  have w223984 := w915505 (b.2.2.2.1 _ w964983.P.w350410)
  have w456816 : e * w343542 ι * w178655 D₀.L D₀.y₀ = w178655 D.L (w343542 ι *ᵥ D₀.y₀) * (e * w343542 ι) := by
    simp only [w178655, pow_two, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [← Matrix.mul_assoc, p1, Matrix.mul_assoc, p1, Matrix.mul_assoc (ad _ _ _)]
  exact w168638 a (v403300 b a) f670928 p1 p2 w223984 w456816
lemma v452872 {N X : ℕ} (s₀ : v699051 D₀) (s₁ : v699051 D) (b : w748115 D₀ D ι N X) : ∃ (r : ℕ) (e : Fin r → w427199 D.n ℝ)
    (s : Fin r → Matrix (Fin D₀.n) (Fin D.n) ℝ), (∀ i, v139598 D (e i)) ∧ ∑ i, e i = 1 ∧ (∀ i j, i ≠ j → e i * e j = 0) ∧
      (∀ i, Sc D₀ D (e i * w343542 ι) (e i) (s i)) ∧ ∀ f, v139598 D₀ f → Nat.card {i // s i * (e i * w343542 ι) = f} * D₀.n = D.n := by
  obtain ⟨r, e, p, e1, o⟩ := w686778 D
  choose s hs using fun i => w404988 b (p i)
  refine ⟨r, e, s, p, e1, o, hs, fun f hf => ?_⟩
  have k : w825663 D₀.L ℝ * ∑ i, s i * (e i * w343542 ι) = (w343542 ι)ᵀ * w825663 D.L ℝ * w343542 ι := w307637 fun u v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u _ᵀ, vecMul_transpose, w891079, w891079, sum_mulVec,
      w963047, ← one_mul (ad D.L ℝ (w343542 ι *ᵥ v)), ← e1, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, trace_sum, trace_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hs i).pm.1.ad, ← (p i).1.ad, mulVec_mulVec, (hs i).ad, ← Matrix.mul_assoc (ad D.L ℝ _), trace_mul_comm _ (s i),
      ← Matrix.mul_assoc (ad D.L ℝ _), ← Matrix.mul_assoc (ad D.L ℝ _), (p i).1, Matrix.mul_assoc (e i),
      ← w381899 (α := ι) ⟨b.2.2.1, b.2.2.2.1⟩, ← mul_assoc, (hs i).pm.1]
    simp only [Matrix.mul_assoc]
  have w433707 : ∀ D : w063846, w343542 (w825663 D.L ℚ) = w825663 D.L ℝ := fun D => Matrix.ext fun _ _ => Rat.cast_intCast _
  obtain ⟨w, hw⟩ : ∃ w : w427199 D₀.n ℚ, w343542 w = ∑ i, s i * (e i * w343542 ι) := ⟨(w825663 D₀.L ℚ)⁻¹ * (ιᵀ * w825663 D.L ℚ * ι),
    ((isUnit_iff_isUnit_det _).2 (w084195 (R := ℝ) D₀.mem).isUnit).mul_left_cancel (by
      rw [k, ← w433707, ← w932100, mul_nonsing_inv_cancel_left _ _ (w084195 D₀.mem).isUnit, w932100, w932100, w433707]; rfl)⟩
  have c := v139598.w361913 (fun i => (hs i).pm) hf
  generalize Nat.card {i // s i * (e i * w343542 ι) = f} = m at c
  have w247127 : w343542 (w - (m : ℚ) • 1) = ∑ i, s i * (e i * w343542 ι) - (m : ℝ) • 1 := by
    rw [← hw]; ext i j; simp [w343542, one_apply, apply_ite (Rat.cast : ℚ → ℝ)]
  have w187560 : w823596 D₀ (w343542 (w - (m : ℚ) • 1)) := fun x => by
    simp only [w247127, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul, (hs _).pm.1 x, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  have ci : ∀ {x : w295602 D₀.n ℚ}, w729349 x = 0 ↔ x = 0 := ⟨fun h => funext fun i => Rat.cast_eq_zero.1 (congrFun h i),
    fun h => h ▸ funext fun _ => Rat.cast_zero⟩
  rcases s₀.2 (LinearMap.ker (w - (m : ℚ) • 1).mulVecLin) fun x y h => ci.1 (by
    rw [mulVecLin_apply, ← w506176, ← w412362, mulVec_mulVec, ← w187560, ← mulVec_mulVec, w506176, ← mulVecLin_apply _ y, ci.2 h, mulVec_zero]) with z | z
  · have u := (mulVec_injective_iff_isUnit.1 (LinearMap.ker_eq_bot.1 z)).map (Rat.castHom ℝ).mapMatrix
    exact (hf.2.2.1 (u.mul_right_eq_zero.1 ((congrArg (· * f) w247127).trans (by rw [sub_mul, c, smul_mul_assoc, one_mul, sub_self])))).elim
  rw [show w - (m : ℚ) • 1 = 0 from toLin'.map_eq_zero_iff.1 (LinearMap.ker_eq_top.1 z)] at w247127
  have t := congrArg trace (sub_eq_zero.1 (w247127.symm.trans (Matrix.map_zero _ Rat.cast_zero)))
  rw [trace_sum, Finset.sum_congr rfl fun i _ => (trace_mul_comm _ _).trans (congrArg trace (hs i).w603763), ← trace_sum, e1, trace_smul,
    trace_one, trace_one, Fintype.card_fin, Fintype.card_fin, smul_eq_mul] at t
  exact_mod_cast t.symm

theorem w152851 : w584338 := by
  rintro D₀ ⟨n, L, a, m⟩ ι ⟨n', L', a', m'⟩ ι' N X N' X' s₀ s₁ s₂ b b' (rfl : n = n')
  obtain ⟨r, e, s, p, e1, o, h, c⟩ := v452872 s₀ s₁ b
  obtain ⟨r', e', s', p', w791086, o', h', c'⟩ := v452872 s₀ s₂ b'
  have n0 : 0 < D₀.n := Nat.pos_of_ne_zero fun z => s₀.1 (funext fun i => (Fin.cast z i).elim0)
  let τ : Fin r ≃ Fin r' := Equiv.ofFiberEquiv (f := fun i => s i * (e i * w343542 ι)) (g := fun i => s' i * (e' i * w343542 ι')) fun f =>
    (Finite.card_eq.1 (by
      by_cases q : v139598 D₀ f
      · exact Nat.eq_of_mul_eq_mul_right n0 ((c f q).trans (c' f q).symm)
      · exact Eq.trans (Nat.card_eq_zero.2 (.inl ⟨fun i => q (i.2 ▸ (h i.1).pm)⟩))
          (Eq.symm (Nat.card_eq_zero.2 (.inl ⟨fun i => q (i.2 ▸ (h' i.1).pm)⟩))))).some
  have t : ∀ i, s' (τ i) * (e' (τ i) * w343542 ι') = s i * (e i * w343542 ι) :=
    Equiv.ofFiberEquiv_map (f := fun i => s i * (e i * w343542 ι)) (g := fun i => s' i * (e' i * w343542 ι')) _
  obtain ⟨g, hg⟩ : ∃ g : w427199 n ℝ, g = ∑ i, e' (τ i) * w343542 ι' * s i := ⟨_, rfl⟩
  have g1 : ∀ i, g * e i = e' (τ i) * w343542 ι' * s i := fun i => by
    rw [hg, Finset.sum_mul, Finset.sum_eq_single i (fun j _ d => by
      rw [← (h j).w302158, Matrix.mul_assoc, Matrix.mul_assoc (s j), o j i d, Matrix.mul_zero, Matrix.mul_zero]) (by simp),
      Matrix.mul_assoc, (h i).w302158]
  have g2 : ∀ i, e' (τ i) * g = e' (τ i) * w343542 ι' * s i := fun i => by
    rw [hg, Finset.mul_sum, Finset.sum_eq_single i (fun j _ d => by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, o' _ _ (τ.injective.ne d.symm), Matrix.zero_mul, Matrix.zero_mul]) (by simp),
      ← Matrix.mul_assoc, (h' _).f670928]
  have w731638 : ∀ i, g * (e i * w343542 ι) = e' (τ i) * w343542 ι' := fun i => by
    rw [← (h i).f670928, ← Matrix.mul_assoc, g1, Matrix.mul_assoc, ← t, ← Matrix.mul_assoc, (h' _).w603763, (h' _).f670928]
  have w969539 : ∀ i, s' (τ i) * g = s i := fun i => by
    rw [← (h' _).w302158, Matrix.mul_assoc, g2, ← Matrix.mul_assoc, t, Matrix.mul_assoc, (h i).w603763, (h i).w302158]
  have gi : g * w343542 ι = w343542 ι' := by
    rw [← Matrix.one_mul (w343542 ι), ← Matrix.one_mul (w343542 ι'), ← w791086, ← τ.sum_comp, τ.sum_comp, w791086.trans e1.symm, Matrix.sum_mul,
      Matrix.mul_sum, e1.trans w791086.symm, ← τ.sum_comp, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun i _ => w731638 i
  have i : Is L L' g (∑ i, e i * w343542 ι * s' (τ i)) := ⟨by
    rw [Finset.mul_sum, ← w791086, ← τ.sum_comp]
    exact Finset.sum_congr rfl fun i _ => by rw [← Matrix.mul_assoc, w731638, (h' _).w603763], fun x => by
    rw [show x = ∑ i, (e i * w343542 ι) *ᵥ s i *ᵥ x by simp only [mulVec_mulVec, (h _).w603763, ← sum_mulVec, e1, one_mulVec], mulVec_sum, w963047,
      w963047, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_mulVec _ g, w731638, (h i).ad, (h' _).ad, Matrix.mul_assoc _ (s' _), w969539, ← Matrix.mul_assoc, ← Matrix.mul_assoc, w731638]⟩
  have w223984 := b.2.2.2.1 _ w964983.P.w350410
  refine ⟨g, ⟨(rank_of_isUnit _ ⟨⟨_, _, i.e, i.e'⟩, rfl⟩).trans (Fintype.card_fin _), rfl, i.h, i.v202846 (a := w343542 ι *ᵥ D₀.y₀) (by
    rw [mulVec_mulVec, gi]; exact b'.2.2.2.1 _ w964983.P.w350410) (w915505 w223984) ((w770728 w223984).ge w964983.P.w350410)⟩, gi, fun ω w => ?_⟩
  have w' : w823596 ⟨n, L, a, m⟩ (w093127 ω) := w823596.map (fun z => (w z).symm) (Rat.castHom ℝ)
  generalize ∑ i, e i * w343542 ι * s' (τ i) = g' at i
  refine ⟨g * w093127 ω * g', w765029 fun x => ?_, by rw [mul_assoc, i.e', mul_one]⟩
  have w456038 := i.h (g' *ᵥ x)
  have w475049 : ad L ℝ (g' *ᵥ x) * w093127 ω = w093127 ω * ad L ℝ (g' *ᵥ x) := w' _
  rw [i.symm.v153197] at w456038
  change ad L' ℝ x * _ = _ * ad L' ℝ x
  rw [← mul_assoc, ← mul_assoc, ← w456038, mul_assoc g, w475049, mul_assoc (g * w093127 ω), i.symm.h]
  simp only [mul_assoc]

end w581521.w926680.A
