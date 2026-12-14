import P.M55320
import P.M34189
import P.M19667

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w608183
open Matrix w581521.L LieModule LieAlgebra
open w581521 Polynomial
theorem w952730 (D : w063846) (hS : W.v699051 D) : w399838.v683949.w957135 D (2 * D.n ^ 2 + 1) := by
  intro y U t E x 𝔱 δ hT
  obtain ⟨⟨hadm, w362383, w853996⟩, ⟨hhom, ⟨N, w986768, w547519⟩, hsep, hreg⟩, -⟩ := hT
  have hn : 0 < D.n := Nat.pos_of_ne_zero fun h => hS.1 (funext fun i => absurd i.2 (by omega))
  have hk : (w825663 D.L ℚ).det ≠ 0 := w084195 D.mem
  have w633647 : (w825663 D.L ℂ).det ≠ 0 := w084195 D.mem
  obtain ⟨w595136, w557112, A, -, hA, -⟩ := w547519
  have hs : w879198.v568754 D.L δ 𝔱 := ⟨hk, hhom.1, w557112, w853996, w362383, hsep, hreg, hn⟩
  have hxp : x ∈ w715738 D.L := connectedComponentIn_subset _ _ hadm.1
  have hfix := w879198.v062926 w853996 hadm.2.2
  have hu : ∀ l ∈ w879198.v657442 δ, ‖l‖ = 1 := fun l hl => by
    obtain ⟨v, w961853, w573381⟩ := w879198.w603000 δ hl
    exact w879198.v892633 hs x hxp hfix w961853 w573381
  have hy : w879198.w947202 D.L δ 𝔱 := ⟨hs, w633647, hu⟩
  obtain ⟨r, hr0, w858070, w032328⟩ := w879198.v163401 hA w595136 hsep hn hu
  have w795580 : (minpoly ℚ δ).natDegree ≤ D.n := by
    have hd := minpoly.dvd ℚ δ (Matrix.aeval_self_charpoly δ)
    have := natDegree_le_of_dvd hd (Matrix.charpoly_monic δ).ne_zero
    rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at this
  have hK : ∀ μ ∈ w879198.v657442 δ, μ ∈ (IntermediateField.adjoin ℚ ((minpoly ℚ δ).rootSet ℂ)).toSubfield :=
    fun μ h => w879198.w525248 μ h
  have hst : ∀ i, (w879198.v424999 (w879198.w685942 δ) (w879198.v657442 δ) (w879198.lam δ i)).map star =
      w879198.v424999 (w879198.w685942 δ) (w879198.v657442 δ) (w879198.lam δ (w879198.w571971 δ i)) := by
    intro i
    rw [show (w879198.v424999 (w879198.w685942 δ) (w879198.v657442 δ) (w879198.lam δ i)).map star =
      (w879198.v424999 (w879198.w685942 δ) (w879198.v657442 δ) (w879198.lam δ i)).map (starRingAut : ℂ ≃+* ℂ) from rfl, w879198.w005483 hs _ (w879198.w025532 i),
      w879198.w050949 hy]
    rfl
  refine ⟨w879198.R hy, N * r, ?_, ⟨⟨hadm, Nat.mul_pos w595136 hr0, w879198.v888293 hy D.mem⟩, fun i => ?_, ?_⟩, w795580, ?_⟩
  · have hr' : r ≤ (2 * N) ^ ((w879198.v657442 δ).card * (w879198.v657442 δ).card) := by exact_mod_cast w858070
    have hd : (w879198.v657442 δ).card ≤ D.n := by rw [w879198.w680342 δ hsep]; exact     w795580
    have h2 : 2 * N ≤ (E + 2) ^ 2 := by nlinarith
    have h3 : (2 * N) ^ ((w879198.v657442 δ).card * (w879198.v657442 δ).card) ≤ ((E + 2) ^ 2) ^ (D.n * D.n) :=
      le_trans (Nat.pow_le_pow_left h2 _) (Nat.pow_le_pow_right (by positivity)           (Nat.mul_le_mul hd hd))
    calc N * r ≤ (E + 2) * ((E + 2) ^ 2) ^ (D.n * D.n) := Nat.mul_le_mul                  (by omega) (hr'.trans h3)
      _ = (E + 2) ^ (2 * D.n ^ 2 + 1) := by rw [← pow_mul, pow_succ'];                    ring_nf
  · refine ⟨w879198.w141434 _, fun p j => ?_, fun p j => w879198.w731404 _ hK (w879198.w025532 i) p j, fun j => w879198.w226548 _ hK i j, hst i,
      fun σ => ?_⟩
    · show IsIntegral ℤ ((((N * r : ℕ) : ℂ) • w879198.v424999 (w879198.w685942 δ) (w879198.v657442 δ) (w879198.lam δ i)) p j)
      rw [Matrix.smul_apply, smul_eq_mul, Nat.cast_mul, mul_assoc]
      have w451192 : IsIntegral ℤ (N : ℂ) := by simpa using (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (N : ℤ)))
      exact w451192.mul (w032328 _ (w879198.w025532 i) p j)
    · have hσ : σ (w879198.lam δ i) ∈ w879198.v532899 δ := by
        refine Finset.mem_erase.2 ⟨fun h => w879198.w942575 i (σ.injective (h.trans (map_one σ).symm)), ?_⟩
        exact w879198.w873726 σ.toRingHom (w879198.w025532 i)
      obtain ⟨j, hj⟩ := w879198.w701297 hσ
      refine ⟨j, ?_⟩
      show (w879198.v424999 (w879198.w685942 δ) (w879198.v657442 δ) (w879198.lam δ i)).map σ = w879198.v424999 (w879198.w685942 δ) (w879198.v657442 δ) (w879198.lam δ j)
      rw [w879198.w005483 hs σ (w879198.w025532 i), ← hj]
  · intro c a ha hz
    exact w879198.w779923 (w879198.R hy) D.mem (fun i => w879198.w576983 hy i) hst _ (fun i p j => w879198.w731404 _ hK (w879198.w025532 i) p j) c a ha hz
  · intro χ hχ
    rw [w879198.w760282, Finset.mem_coe] at hχ
    refine ⟨?_, hu χ hχ⟩
    rw [Nat.cast_mul, mul_comm (N : ℂ), mul_assoc]
    have hri : IsIntegral ℤ (r : ℂ) := by simpa using (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (r : ℤ)))
    exact hri.mul (w879198.w720443 hA hχ)
end w581521.w608183
namespace w581521.w608183.w421579
open Matrix NumberField
open E (w870640)
open W (v699051 w748115)
open w926680 (w871141)
theorem w912281 (hA : w810138.F.w781405) (hB : w552144) : ∀ D, v699051 D → ∀ f, ∃ c ≤ ((w825663 D.L ℤ).det.natAbs + 1) * (D.n * f + 1), w399838.v683949.w659573 D f c := by
  classical
  refine fun D w563522 f => ⟨((w825663 D.L ℤ).det.natAbs + 1) * (D.n * f + 1), le_rfl, fun F _ ε tr hf w844360 id ε0 hε sc => ?_⟩
  choose x hx using fun φ : F →+* ℂ => (hA F.toSubfield (Module.finBasis ℚ F).equivFun.injective.countable).1 φ
  haveI : IsTotallyReal F := ⟨fun v => InfinitePlace.isReal_iff.2 (ComplexEmbedding.isReal_iff.2 (RingHom.ext fun z =>
    (tr.2 _ (hx v.embedding z ▸ (tr.2 z z.2 _).1) (.refl ℂ)).2))⟩
  obtain ⟨ε, rfl⟩ : ∃ ε₀ : w427199 D.n F, ε₀.map (algebraMap F ℂ) = ε := ⟨of fun i j => ⟨_, w844360 i j⟩, rfl⟩
  obtain ⟨D₁, P, ι, m, O, X, ⟨s1, n1, w910061, dt, ci⟩, one, e1, e2, w168457, om, kl, w807418⟩ := hB F D ε w563522
    (fun y => w506545 (algebraMap F ℂ) (by rw [v817012, v817012, v620471, hε])) (w506545 (algebraMap F ℂ) (by rw [v817012, id])) (fun z => ε0 (by rw [z, v674970]))
    fun Y y => by
      obtain ⟨z, e⟩ := sc _ (w543918 (algebraMap F ℂ) y)
      obtain ⟨i, hi⟩ := Function.ne_iff.1 ε0
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hi
      rw [← v817012] at e
      have : algebraMap F ℂ ((ε * Y) i j / ε i j) = z := by
        rw [map_div₀]; exact (div_eq_iff hj).2 (congrFun (congrFun e i) j)
      exact ⟨(ε * Y) i j / ε i j, w506545 (algebraMap F ℂ) (e.trans (Matrix.ext fun a b => by
        rw [← this]; exact (map_mul (algebraMap F ℂ) _ _).symm))⟩
  have w456038 : (w825663 D₁.L ℂ).det ≠ 0 := w581521.L.w084195 D₁.mem
  obtain ⟨J, w997307, w683407⟩ : ∃ J, w650035 F J ∧ w825663 D₁.L ℂ * J = (P.map (algebraMap F ℂ))ᵀ * w825663 D.L ℂ :=
    ⟨((w825663 D₁.L F)⁻¹ * (Pᵀ * w825663 D.L F)).map (algebraMap F ℂ), fun i j => Subtype.prop _, by
      rw [← w323583 (algebraMap F ℂ), ← v817012, mul_nonsing_inv_cancel_left _ _ (w581521.L.w084195 D₁.mem).isUnit, v817012, w323583]; rfl⟩
  have w370917 : w650035 F (P.map (algebraMap F ℂ)) := fun i j => Subtype.prop _
  have S : ∑ σ ∈ Finset.univ.image x, (J * P.map (algebraMap F ℂ)).map σ = 1 := w215329 w456038 <| by
    rw [Finset.sum_image fun a _ b _ e => RingHom.ext fun z => by rw [← hx, ← hx, e], mul_one, Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun τ _ => ?_) kl.symm
    rw [← w323583 (x τ), ← v817012, ← Matrix.mul_assoc, w683407, ← w323583 (algebraMap F ℂ), ← transpose_map, ← v817012, ← v817012]
    exact Matrix.ext fun i j => hx τ _
  have U (σ : w509195) : ∃! τ, τ ∈ Finset.univ.image x ∧ w822690 F σ τ := ⟨x ((σ : ℂ →+* ℂ).comp (algebraMap F ℂ)),
    ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), fun z m => (hx ((σ : ℂ →+* ℂ).comp (algebraMap F ℂ)) ⟨z, m⟩).symm⟩, fun τ ⟨p, r⟩ => by
      obtain ⟨φ, -, rfl⟩ := Finset.mem_image.1 p
      exact congrArg x (RingHom.ext fun z => (hx φ z).symm.trans (r z z.2).symm)⟩
  have w903079 : ∀ i k, IsIntegral ℤ ((discr F : ℂ) * (w825663 D.L ℂ * P.map (algebraMap F ℂ)) i k) := fun i k => by
    rw [← w323583 (algebraMap F ℂ), ← v817012, ← map_intCast (algebraMap F ℂ), map_apply, ← map_mul]
    exact (w807418 i k).map (algebraMap F ℂ).toIntAlgHom
  have w195518 (z) (m : z ∈ F) : ∃ ω ∈ w481399 D₁.L ℚ, P.map (algebraMap F ℂ) * w871141 ω = z • P.map (algebraMap F ℂ) :=
    (om ⟨z, m⟩).imp fun ω h => ⟨h.1, by
      rw [show w871141 ω = (ω.map (Rat.cast : ℚ → F)).map (algebraMap F ℂ) from Matrix.ext fun _ _ => (map_ratCast (algebraMap F ℂ) _).symm, ← v817012, h.2]; rfl⟩
  replace w168457 := w540021 (algebraMap F ℂ) w168457
  replace e1 := (v817012 (algebraMap F ℂ) _ _).symm.trans (congrArg (Matrix.map · (algebraMap F ℂ)) e1)
  replace e2 : P.map (algebraMap F ℂ) * w622489 ℂ ι = ε.map (algebraMap F ℂ) := by
    rw [← e2, v817012]; exact congrArg _ (Matrix.ext fun _ _ => (map_intCast (algebraMap F ℂ) _).symm)
  generalize P.map (algebraMap F ℂ) = J' at *
  generalize ε.map (algebraMap F ℂ) = ε' at *
  have w022695 : J * ε' = J := (w638888 w456038 w683407 (A := 1) (A' := 1) (by rw [e1, Matrix.mul_one]) (by simp) (w622365 hε)).symm.trans J.one_mul
  have ja (y) : ad D₁.L ℂ y * J = J * ad D.L ℂ (J' *ᵥ y) := by
    simpa using w638888 w456038 w683407 (w168457 y) ((w581521.L.w003932 y).trans (mul_neg _ _).symm) ((w581521.L.w003932 _).trans (mul_neg _ _).symm)
  have or (σ : w509195) (n : ¬ w822690 F σ (.refl ℂ)) : J' * J.map σ = 0 := by
    obtain ⟨z, n⟩ := not_forall.1 n
    obtain ⟨m, n⟩ := Classical.not_imp.1 n
    obtain ⟨ω, c, e⟩ := w195518 z m
    have p : w871141 ω * J = z • J := by
      simpa using w638888 w456038 w683407 (A := w871141 ω) (A' := w871141 ω) (B := z • 1) (B' := z • 1) (by simpa using e) (w622365 (w543918 (Rat.castHom ℂ) c)) (by simp)
    have p' : w871141 ω * J.map σ = σ z • J.map σ := by
      rw [← w085679 σ, ← v817012, p]; exact Matrix.ext fun _ _ => map_mul σ _ _
    refine (smul_eq_zero_iff_right (sub_ne_zero.2 n)).1 ?_
    rw [sub_smul, ← Matrix.mul_smul, ← p', ← Matrix.mul_assoc, e, Matrix.smul_mul]; exact sub_self _
  have w403562 : J' * J = ε' := by
    obtain ⟨τ, ⟨p, r⟩, u⟩ := U (.refl ℂ)
    have := congrArg (J' * · * w622489 ℂ ι) S
    simp only [Matrix.mul_sum, Matrix.mul_one] at this
    rw [Finset.sum_eq_single_of_mem τ p fun μ p' n => by
      rw [v817012, ← Matrix.mul_assoc, or μ fun e => n (u μ ⟨p', w398216 e⟩), Matrix.zero_mul], ← w548210 (w540095 w997307 w370917) r] at this
    change J' * (J * J') * _ = _ at this
    rwa [Matrix.mul_assoc, Matrix.mul_assoc, e2, w022695] at this
  have w707046 : J * J' ∈ w481399 D₁.L ℂ := fun y => by rw [Matrix.mul_assoc, w168457, ← Matrix.mul_assoc, ← ja, Matrix.mul_assoc]
  have w030712 : J * J' * J = J := by rw [Matrix.mul_assoc, w403562, w022695]
  have a1 (y) : J' * ad D₁.L ℂ (J *ᵥ y) = ad D.L ℂ y * J' := by rw [w168457, mulVec_mulVec, w403562, w061318 hε, hε, Matrix.mul_assoc, e1]
  have a2 (y) : ad D₁.L ℂ (J *ᵥ y) * J = J * ad D.L ℂ y := by rw [ja, mulVec_mulVec, w403562, w061318 hε, ← Matrix.mul_assoc, w022695]
  have z0 (D : w063846) : 0 < (w825663 D.L ℤ).det.natAbs := Int.natAbs_pos.2 fun z => w581521.L.w084195 (R := ℚ) D.mem
    ((Int.cast_det (w825663 D.L ℤ)).symm.trans (by rw [z, Int.cast_zero]))
  have p0 : 0 < (discr F).natAbs * (w825663 D.L ℤ).det.natAbs := Nat.mul_pos (Int.natAbs_pos.2 (discr_ne_zero F)) (z0 D)
  replace n1 : D₁.n + 1 ≤ D.n * f + 1 := Nat.succ_le_succ (n1.trans (Nat.mul_le_mul_left _ (by convert hf)))
  refine ⟨D₁, (w825663 D₁.L ℤ).det.natAbs * ((discr F).natAbs * (w825663 D.L ℤ).det.natAbs),
    (Nat.le_succ _).trans (n1.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))), (Nat.mul_le_mul_right _ dt).trans ?_,
    ⟨⟨ι, J, J', m, O, X, _, ⟨s1, Nat.mul_pos (z0 D₁) p0, ⟨w910061.1, w910061.2.1, w910061.2.2.1, w910061.2.2.2.1, w910061.2.2.2.2.1.trans
      (Int.ofNat_le.2 (Nat.le_mul_of_pos_right _ p0)), w910061.2.2.2.2.2⟩, Int.natAbs_dvd_natAbs.1 (dvd_mul_right _ _), ci⟩, one,
      ⟨w403562, w022695, e1, by rw [Matrix.mul_assoc, e2, w022695], w707046, fun ω c => ?_, fun y => ?_⟩, w997307, w370917,
      w815650 ?_ (w119535 (L := D₁.L) (d := discr F) fun i j => ?_), w815650 ?_ (w119535 w903079), fun σ => ⟨or σ, U σ⟩, S⟩⟩⟩
  · rw [← pow_succ, pow_mul, pow_succ' _ (w825663 D.L ℤ).det.natAbs]
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.le_add_right _ 2) (Nat.lt_pow_self (by omega)).le) _).trans
      (Nat.pow_le_pow_right (by positivity) n1)
  · obtain ⟨z, e⟩ := sc (J' * ω * J) fun y => by
      rw [Matrix.mul_assoc, ← a2, ← Matrix.mul_assoc, Matrix.mul_assoc J', c, ← Matrix.mul_assoc, a1]
      simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, e1] at e
    refine ⟨z, ?_⟩
    conv_lhs => rw [← w030712, ← Matrix.mul_assoc, w848276 D₁ c w707046, Matrix.mul_assoc J, Matrix.mul_assoc J, e, Matrix.mul_smul, w022695]
  · rw [Matrix.mul_assoc, ← a1, ← Matrix.mul_assoc, ← w061318 w707046, mulVec_mulVec, w030712]
  · rw [Int.natAbs_mul, ← mul_assoc]; exact dvd_mul_right _ _
  · rw [w683407, ← w581521.L.w804354, ← transpose_mul]; exact w903079 j i
  · rw [Int.natAbs_mul, mul_comm]; exact dvd_mul_left _ _
end w581521.w608183.w421579
