import P.M46347
import P.M81988

noncomputable section

namespace w439130.w893729.v999155.w386538

open Module w902588 IntermediateField v425721 v234420 Filter w848704 Val
open scoped Classical NNReal

theorem w602428 (cl : w325526) (re : v703907) {S : v088177} {k K : Type} [Field k] [Field K] [Algebra k K]
    [w030724 k K] {D : w194980 k K S} (hD : D.w619450) (ν : Fin S.g) (n : ℕ) (t : w941028 S) :
    D.gen ν n t ∈ D.X.R (2 * S.n₀ + S.n₁ + 1 : ℕ) 0 ∧ ∀ j, v753664 (D.Q (S.σ j)) (D.gen ν n t) ((D.v382616 ν).w083519 n j t) := by
  obtain ⟨m1, w066881, w894543, w258653, w743280⟩ := w622321 S.n₀ S.n₁
  obtain ⟨q0, hE, bas⟩ := hD.cell ν
  have mem (w hw i) := v359387.v509008 (bas w hw) i
  have re := re k K D.X S.s D.b hD.branch
  have hg (j) : D.Q j ∈ w623496 D.X D.b S.L := hD.w623496.1.le ⟨j, rfl⟩
  have w994966 {w : ℕ} {φ} (h : φ ∈ D.X.R w 0) (j) : v753664 (D.Q j) φ ((D.Q j).val φ) :=
    ⟨((re w φ h).2.2.2 _ (hg j).1 (hg j).2.1).1, rfl⟩
  have w715274 {w : ℕ} {φ} (h : φ ∈ D.X.R w 0) (j) : v753664 (D.Q j) (D.X.D φ) ((D.Q j).val (D.X.D φ)) :=
    ⟨((re w φ h).2.2.2 _ (hg j).1 (hg j).2.1).2, rfl⟩
  have mul {w w' : ℕ} {φ ψ} (h : φ ∈ D.X.R w 0) (h' : ψ ∈ D.X.R w' 0) (e : w + w' = 2 * S.n₀ + S.n₁ + 1) :
    φ * ψ ∈ D.X.R (2 * S.n₀ + S.n₁ + 1 : ℕ) 0 := e ▸ (re w φ h).1 w' ψ h'
  have e2 : 2 + (2 * S.n₀ + S.n₁ - 1) = 2 * S.n₀ + S.n₁ + 1 := by have := hD.low.2.1; omega
  rcases t with t | t | t
  · exact ⟨mul ((re _ _ (mem _ w066881 _)).2.1 _ (mem _ w066881 _)) (mem _ w894543 _) (by omega), fun j =>
      (((w994966 (mem _ w066881 _) _).mul cl (w715274 (mem _ w066881 _) _)).v121055 cl
        ((w994966 (mem _ w066881 _) _).mul cl (w715274 (mem _ w066881 _) _))).mul cl (w994966 (mem _ w894543 _) _)⟩
  · simp only [w194980.gen, v476208.w083519, Matrix.of_apply, Sum.elim_inr, Sum.elim_inl]
    split_ifs
    · exact ⟨mul (mem _ m1 _) (mem _ w258653 _) e2, fun j => (w994966 (mem _ m1 _) _).mul cl (w994966 (mem _ w258653 _) _)⟩
    · exact ⟨zero_mem _, fun j => by simpa using v753664.const cl (y := D.Q (S.σ j)) 0⟩
  · exact ⟨Submodule.smul_mem _ _ (mem _ w743280 _), fun j => (w994966 (mem _ w743280 _) _).smul cl _⟩

theorem w323087 (cl : w325526) (w654577 : v425721.v602443) (re : v703907) : v388836 := by
  intro S k K _ _ _ _ D hD v w573381 ν n
  let g := D.gen ν n
  have g1 := w602428 cl re hD ν n
  obtain ⟨m1, w066881, w894543, w258653, w743280⟩ := w622321 S.n₀ S.n₁
  obtain ⟨q0, hE, bas⟩ := hD.cell ν
  have mem (w hw i) := v359387.v509008 (bas w hw) i
  have re := re k K D.X S.s D.b hD.branch
  have hg (j) : D.Q j ∈ w623496 D.X D.b S.L := hD.w623496.1.le ⟨j, rfl⟩
  have w994966 {w : ℕ} {φ} (h : φ ∈ D.X.R w 0) (j) : v753664 (D.Q j) φ ((D.Q j).val φ) :=
    ⟨((re w φ h).2.2.2 _ (hg j).1 (hg j).2.1).1, rfl⟩
  have w715274 {w : ℕ} {φ} (h : φ ∈ D.X.R w 0) (j) : v753664 (D.Q j) (D.X.D φ) ((D.Q j).val (D.X.D φ)) :=
    ⟨((re w φ h).2.2.2 _ (hg j).1 (hg j).2.1).2, rfl⟩
  have mul {w w' : ℕ} {φ ψ} (h : φ ∈ D.X.R w 0) (h' : ψ ∈ D.X.R w' 0) (e : w + w' = 2 * S.n₀ + S.n₁ + 1) :
    φ * ψ ∈ D.X.R (2 * S.n₀ + S.n₁ + 1 : ℕ) 0 := e ▸ (re w φ h).1 w' ψ h'
  have e2 : 2 + (2 * S.n₀ + S.n₁ - 1) = 2 * S.n₀ + S.n₁ + 1 := by have := hD.low.2.1; omega
  have inj {φ ψ} (h : φ ∈ D.X.R (2 * S.n₀ + S.n₁ + 1 : ℕ) 0) (h' : ψ ∈ D.X.R (2 * S.n₀ + S.n₁ + 1 : ℕ) 0)
      (e : ∀ j, (D.Q (S.σ j)).val φ = (D.Q (S.σ j)).val ψ) : φ = ψ := by
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp ((bas _ w743280).2.ge (sub_mem h h'))
    have : a = 0 := Matrix.eq_zero_of_vecMul_eq_zero hE (funext fun j => by
      have h1 := (v753664.v078602 cl Finset.univ fun i _ => (w994966 (mem _ w743280 i) (S.σ j)).smul cl (a i)).2
      rw [ha, ((w994966 h _).v121055 cl (w994966 h' _)).2, e, sub_self] at h1
      exact h1.symm)
    rw [← sub_eq_zero, ← ha, this]
    simp
  have pos : 0 < w085440 v ((D.v382616 ν).w083519 n) 1 := by
    refine lt_of_lt_of_le ?_ (((w654577.w581994 k _ _ ((D.v382616 ν).w083519 n)).2 v 1 fun _ => zero_le_one).2.1
      fun t => .inr (.inr t))
    have : ((D.v382616 ν).w083519 n).submatrix id (fun t => .inr (.inr t)) =
      D.q ν • ((D.v382616 ν).E.submatrix id S.σ).transpose := rfl
    rw [this, Matrix.det_smul, Matrix.det_transpose]
    simpa using v.pos (mul_ne_zero (pow_ne_zero _ q0) hE)
  have one (t : w941028 S) : ∃ c, (1 : w941028 S → ℝ) t = v c := ⟨1, by simp⟩
  have c1 (t) : ∃ c, (D.v382616 ν).w676237 v n t = v c := by
    obtain ⟨c, hc⟩ := (w654577.w750514 k _ _ v ((D.v382616 ν).w083519 n) 1 w573381 one).1
    rcases t with t | t
    exacts [⟨1, by simp [v476208.w676237]⟩, ⟨c⁻¹, by simp [v476208.w676237, hc]⟩]
  refine ⟨c1, ?_, fun η => ?_⟩
  · refine lt_of_lt_of_le ?_ (((w654577.w581994 k _ _ ((D.v382616 ν).w722740 n)).2 v _ fun t =>
      (c1 t).elim fun c h => h ▸ v.nonneg c).2.1 Sum.inl)
    have : ((D.v382616 ν).w722740 n).submatrix id Sum.inl = 1 := by
      ext i j
      simp [v476208.w722740, Matrix.one_apply]
    simp [this, v476208.w676237]
  have key (a : Fin (dim S.g 2) → k) (j) : (∃ c : w941028 S → k, (∀ t, v (c t) ≤ 1) ∧
      (∑ i, a i • D.G ν 2 i) * D.G ν _ j = ∑ t, c t • g t) ↔ ∀ σ i,
        v (∑ l, a l * (D.v382616 ν).w722740 n l (.inr (j, σ, i))) * (D.v382616 ν).w676237 v n (.inr (j, σ, i)) ≤ 1 := by
    have h1 (l) := ((v753664.v078602 cl Finset.univ fun i _ => (w994966 (mem _ m1 i) (S.σ l)).smul cl (a i)).mul cl
      (w994966 (mem _ w258653 j) _)).2
    have h2 (c : w941028 S → k) (l) := (v753664.v078602 cl Finset.univ fun t _ => ((g1 t).2 l).smul cl (c t)).2
    have h3 (c : w941028 S → k) : (∀ l, (D.Q (S.σ l)).val ((∑ i, a i • D.G ν 2 i) * D.G ν _ j) =
        (D.Q (S.σ l)).val (∑ t, c t • g t)) ↔ (∑ i, a i • fun l => (D.v382616 ν).A i (S.σ l) * (D.v382616 ν).D j (S.σ l)) =
          ((D.v382616 ν).w083519 n).mulVec c := by
      rw [funext_iff]
      refine forall_congr' fun l => ?_
      rw [h1, h2, Finset.sum_mul, Finset.sum_apply]
      exact Eq.congr (Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
    refine Iff.trans (exists_congr fun c => and_congr_right fun _ => Iff.trans ⟨fun h l => by rw [h], inj
      (mul (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (mem _ m1 i)) (mem _ w258653 j) e2)
      (Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (g1 t).1)⟩ (h3 c))
      ((w654577.span k _ _ v _ 1 w573381 one pos _).trans (forall₂_congr fun σ i => ?_))
    rw [← Matrix.cramer_apply, map_sum, Finset.sum_apply, v476208.w676237, Sum.elim_inr, mul_inv_le_iff₀ pos, one_mul]
    simp only [Matrix.cramer_apply, Matrix.det_updateCol_smul]
    rfl
  have w962180 (a : Fin (dim S.g 2) → k) : w225675 v ((D.v382616 ν).w722740 n) ((D.v382616 ν).w676237 v n) a ≤ 1 ↔ (∀ i, v (a i) ≤ 1) ∧
      ∀ j σ i, v (∑ l, a l * (D.v382616 ν).w722740 n l (.inr (j, σ, i))) * (D.v382616 ν).w676237 v n (.inr (j, σ, i)) ≤ 1 := by
    refine Iff.trans ⟨fun h t => (le_ciSup (Finite.bddAbove_range _) t).trans h, fun h => Real.iSup_le h zero_le_one⟩
      (Sum.forall.trans (and_congr ?_ ?_))
    · simp [v476208.w722740, v476208.w676237]
    · simp only [Prod.forall]
  have w246440 (φ) := w213576 w573381 (g := g) (A := {φ | ∃ i i' l, φ = (D.G ν S.n₀ i * D.X.D (D.G ν S.n₀ i') -
      D.G ν S.n₀ i' * D.X.D (D.G ν S.n₀ i)) * D.G ν S.n₁ l} ∪ {φ | ∃ (i : Fin (dim S.g 2)) (l : _), n ≤ i ∧
        φ = D.G ν 2 i * D.G ν (2 * S.n₀ + S.n₁ - 1) l} ∪ .range fun i => D.q ν • D.G ν (2 * S.n₀ + S.n₁ + 1) i)
    (by
      rintro _ ((⟨i, i', l, rfl⟩ | ⟨i, l, h, rfl⟩) | ⟨i, rfl⟩)
      exacts [⟨.inl (i, i', l), rfl⟩, ⟨.inr (.inl (i, l)), if_pos h⟩, ⟨.inr (.inr i), rfl⟩])
    (by
      rintro (t | t | t)
      · exact .inl (.inl (.inl ⟨_, _, _, rfl⟩))
      · by_cases h : n ≤ t.1.1
        exacts [.inl (.inl (.inr ⟨_, _, h, if_pos h⟩)), .inr (if_neg h)]
      · exact .inl (.inr ⟨t, rfl⟩)) φ
  have w156478 := w213576 w573381 (g := D.G ν 2) (fun _ h => h) fun t => .inl ⟨t, rfl⟩
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨a, ha, rfl⟩ := (w156478 η).mp h1
    exact ⟨a, (w962180 a).mpr ⟨ha, fun j => (key a j).mp ((w246440 _).mp (h2 j))⟩, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨(w156478 _).mpr ⟨a, ((w962180 a).mp ha).1, rfl⟩, fun j => (w246440 _).mpr ((key a j).mpr (((w962180 a).mp ha).2 j))⟩

theorem w114963 (cl : w325526) (re : v703907) : w729556 := by
  intro S k K _ _ _ _ D hD v ν n m
  obtain ⟨q0, hE, bas⟩ := hD.cell ν
  replace bas := bas _ (w622321 S.n₀ S.n₁).2.2.2.2
  have hg (j) : D.Q j ∈ w623496 D.X D.b S.L := hD.w623496.1.le ⟨j, rfl⟩
  have co (t) (c : Fin (dim S.g (2 * S.n₀ + S.n₁ + 1)) → k) (h : D.gen ν n t = ∑ j, c j • D.G ν _ j) (j) :
      (D.v382616 ν).v724479 n t j = c j := by
    have : (fun l => (D.v382616 ν).w083519 n l t) = ∑ i, c i • (D.v382616 ν).E.submatrix id S.σ i := funext fun l => by
      rw [← ((w602428 cl re hD ν n t).2 l).2, h, Finset.sum_apply]
      exact (v753664.v078602 cl Finset.univ fun i _ => v753664.smul cl ⟨((re k K D.X S.s D.b hD.branch _ _
        (v359387.v509008 bas i)).2.2.2 _ (hg _).1 (hg _).2.1).1, rfl⟩ (c i)).2
    rw [v476208.v724479, this, Matrix.det_updateRow_sum, smul_eq_mul, mul_div_cancel_right₀ _ hE]
  have key (t) (ρ : ℕ → ℝ) (hρ : ∀ j, 0 < ρ j) (δ : ℝ) :
      w067722 v (D.G ν (2 * S.n₀ + S.n₁ + 1)) n (fun j => Real.exp δ * ρ j) (D.gen ν n t) ↔
        ∀ j : {j : Fin (dim S.g (2 * S.n₀ + S.n₁ + 1)) // j.1 < n},
          v ((D.v382616 ν).v724479 n t j) * (ρ j.1)⁻¹ ≤ Real.exp δ := by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp (bas.2.ge (w602428 cl re hD ν n t).1)
    simp only [mul_inv_le_iff₀ (hρ _)]
    exact ⟨fun ⟨c, h1, h2⟩ j => by rw [co t c h1]; exact h2 j j.2,
      fun h => ⟨c, hc.symm, fun j hj => by rw [← co t c hc.symm]; exact h ⟨j, hj⟩⟩⟩
  have w456038 (t) := key (.inl t) _ fun j => pow_pos (v.pos q0) (m j)
  have w475049 (t) := key (.inr (.inl t)) _ fun _ => v.pos q0
  refine ⟨Real.log_nonneg (le_max_left _ _), fun δ hδ => ?_⟩
  rw [v476208.w717044, Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos), max_le_iff, and_iff_right (Real.one_le_exp hδ)]
  refine ⟨fun h => ?_, fun h => Real.iSup_le (fun ⟨t, j⟩ => ?_) (Real.exp_pos δ).le⟩
  · have h' (t j) := (le_ciSup (Finite.bddAbove_range _) (t, j)).trans h
    refine ⟨fun i i' l => (w456038 (i, i', l) δ).mpr (h' (.inl _)), fun i l hi => ?_⟩
    have := (w475049 (i, l) δ).mpr (h' (.inr (.inl _)))
    rwa [show D.gen ν n (.inr (.inl (i, l))) = _ from if_pos hi] at this
  rcases t with t | t | t
  · exact (w456038 t δ).mp (h.wr _ _ _) j
  · refine (w475049 t δ).mp ?_ j
    by_cases hi : n ≤ t.1.1
    · rw [show D.gen ν n (.inr (.inl t)) = _ from if_pos hi]
      exact h.sq _ _ hi
    · rw [show D.gen ν n (.inr (.inl t)) = _ from if_neg hi]
      exact ⟨0, by simp, fun _ _ => (map_zero v).trans_le (mul_pos (Real.exp_pos δ) (v.pos q0)).le⟩
  · exact (mul_zero _).trans_le (Real.exp_pos δ).le

end w439130.w893729.v999155.w386538
