import P.M70851

set_option autoImplicit false
noncomputable section
namespace w581521.w234091.w236753
open Matrix w174642.B Module
open w810138 (v460876 w300491 w613553 w467740 w238469 w499241 w040329 v886128 toR w217070)
variable {n n' : ℕ}
theorem v262981 (f : w295602 n ℚ →ₗ[ℚ] w295602 n' ℚ) (U : w508236 n) : Set.InjOn f U ↔ finrank ℚ U ≤ finrank ℚ (U.map f) := by
  have := (f.domRestrict U).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict] at this
  rw [Set.injOn_iff_injective]
  change Function.Injective (f.domRestrict U) ↔ _
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
  omega
theorem w149188 (α : Matrix (Fin n') (Fin n) ℚ) (x : w295602 n ℚ) : w729349 (α *ᵥ x) = w343542 α *ᵥ w729349 x :=
  funext ((Rat.castHom ℝ).map_mulVec α x)
theorem w216588 {A : Matrix (Fin n') (Fin n) ℤ} {α : Matrix (Fin n') (Fin n) ℚ} {d : ℚ} (e : A.map (Int.cast : ℤ → ℚ) = d • α)
    (a : w295602 n ℤ) : w684624 (A *ᵥ a) = d • α *ᵥ w684624 a :=
  (funext ((Int.castRingHom ℚ).map_mulVec A a)).trans ((congrArg (· *ᵥ w684624 a) e).trans (smul_mulVec _ _ _))
theorem w579117 {V : Type} [AddCommGroup V] [Module ℝ V] {U : w508236 n} {f f' : w295602 n ℝ →ₗ[ℝ] V} (h : ∀ x ∈ U, f (w729349 x) = f' (w729349 x))
    {z} (m : z ∈ w398963 U) : f z = f' z := LinearMap.eqOn_span' (Set.forall_mem_image.2 h) m

theorem w199536 : w439917 := by
  rintro m0 k w265582 w779923 sp w942729 w603763 S D g U ρ σ y y' u τ τ' v ⟨r1, r2, w080042, w773159, r, w126696, w884570⟩ m m' c
  obtain ⟨E, _, π, s⟩ := sp g
  obtain ⟨b, rfl, h⟩ := w326895 s
  obtain ⟨T, t, ex⟩ := w942729 g E _ π s
  obtain ⟨w, w383109, a⟩ := ex σ τ τ' v m' c
  obtain ⟨l, hl⟩ := (v153280 ℚ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h.w843041)
  obtain ⟨α, e⟩ : ∃ α : Matrix (Fin E.n) (Fin D.n) ℚ, ∀ x ∈ U, v153280 ℚ b (α *ᵥ x) = ρ x := ⟨LinearMap.toMatrix' (l ∘ₗ ρ), fun x p => by
    obtain ⟨z, q⟩ := h.w246833 (w773159 x p).1
    rw [← toLin'_apply, toLin'_toMatrix', LinearMap.comp_apply, ← q]
    exact congrArg _ (LinearMap.congr_fun hl z)⟩
  have e' : ∀ z ∈ w398963 U, v153280 ℝ b (w343542 α *ᵥ z) = r z := fun z => w579117 (f := v153280 ℝ b ∘ₗ (w343542 α).mulVecLin) fun x p => by
    rw [w126696, ← e x p, w746477, w149188]; rfl
  obtain ⟨U', β, ⟨w087246, -, w105579⟩, w358612, w862949, w343697, -⟩ := w779923 D E (w964141 (S.C D)) T σ U α y y' u _ _ w (w603763 g E _ π s T t D _)
    ⟨r1, h.bij.1 r2, fun x p => ⟨fun x' p' => h.w843041 (by rw [h.w059037, e x p, e x' p', e _ (r1.1.2.1 x p x' p'), (w773159 x p).2 x' p']),
      h.w843041 (smul_right_injective _ (two_ne_zero (α := ℝ)) (by
        have o : w729349 x ∈ w398963 U := Submodule.subset_span ⟨x, p, rfl⟩
        change (2 : ℝ) • _ = (2 : ℝ) • _
        rw [e' _ (r1.1.2.2 x p), ← w884570 _ o, h.w059037, w149188, e' _ o, h.w040329 τ r2, smul_sub, smul_mul_assoc, mul_smul_comm]))⟩⟩ m w383109
  obtain ⟨u', wf, -⟩ := (m0 D (w964141 (S.C D)) σ y y' u m).1
  obtain ⟨w', wf', -⟩ := (m0 E T σ _ _ w w383109).1
  have i : Set.InjOn β.mulVecLin U' := (v262981 _ _).2 (w862949.trans_le (((v262981 α.mulVecLin U).1 fun x p x' p' z =>
    w080042 p p' ((e x p).symm.trans ((congrArg _ z).trans (e x' p')))).trans
      (k E w w' wf' _ _ (((w265582 D E u u' w w' α wf wf').2 U U' β w343697 w358612).1 ((k D u u' wf U U' w358612).2.2.2.2 w862949.le).1).1).1))
  obtain ⟨d, A₀, B₀, d0, eA, eB, q⟩ := w343697
  refine ⟨U', v153280 ℚ b ∘ₗ β.mulVecLin, ⟨w087246, m'.tgt, fun x p x' p' z => i p p' (h.w843041 z), fun x p => ⟨h.w154094 _, fun x' p' =>
    (congrArg (v153280 ℚ b) ((w105579 x p).1 x' p')).trans (h.w059037 _ _)⟩, v153280 ℝ b ∘ₗ (w343542 β).mulVecLin,
    fun x => (congrArg (v153280 ℝ b) (w149188 β x).symm).trans (w746477 _).symm, fun x p => ?_⟩, w358612, d, d0, fun N o x x' A B p p' z hA hB => ?_⟩
  · change _ * v153280 ℝ b (w343542 β *ᵥ x) - v153280 ℝ b (w343542 β *ᵥ x) * _ = (2 : ℝ) • v153280 ℝ b (w343542 β *ᵥ _)
    rw [h.w040329 τ' m'.tgt, smul_mul_assoc, mul_smul_comm, ← smul_sub, ← h.w059037]
    exact congrArg (fun y => (2 : ℝ) • v153280 ℝ b y) (w579117 (f := (ad E.L ℝ (π τ')).mulVecLin ∘ₗ (w343542 β).mulVecLin)
      (f' := (w343542 β).mulVecLin ∘ₗ (ad D.L ℝ y').mulVecLin)
      (fun x p => (congrArg (ad E.L ℝ (π τ') *ᵥ ·) (w149188 β x).symm).trans (w105579 x p).2) p)
  · refine w810138.w047994.w944662 (a N o (A₀ *ᵥ x) A _ (by rw [hA, w216588 eA, map_smul, e _ p]) (w608722 _))
      (w810138.w047994.w904567 ?_ (w810138.w047994.w696348 _ _))
    obtain rfl : B = v153280 ℤ b (B₀ *ᵥ x') := w423111 (by rw [hB, w608722, w216588 eB, map_smul]; rfl)
    have j : ∀ i, (N : ℤ) ∣ (w N *ᵥ A₀ *ᵥ x - B₀ *ᵥ x') i := fun i => by
      rw [show w N *ᵥ A₀ *ᵥ x - B₀ *ᵥ x' = (w N * A₀ - B₀ * u N) *ᵥ x + B₀ *ᵥ ((u N - u (d * N)) *ᵥ x + (u (d * N) *ᵥ x - x')) by
        simp only [sub_mulVec, ← mulVec_mulVec, mulVec_add, mulVec_sub]; abel]
      refine dvd_add (q N o x p i) (Finset.dvd_sum (s := Finset.univ) (f := fun j => B₀ i j * _) fun j _ => Dvd.dvd.mul_left ?_ _)
      exact dvd_add (Finset.dvd_sum (s := Finset.univ) (f := fun l => (u N - u (d * N)) j l * x l) fun l _ =>
        ((wf.w555095 N _ (Nat.mul_pos d0 o) (Dvd.intro_left _ rfl)).1 j l).mul_right _)
        ((Int.natCast_dvd_natCast.2 (Dvd.intro_left _ rfl)).trans (z j))
    intro i i'
    rw [← map_sub, w845736, Matrix.sum_apply]
    exact Finset.dvd_sum fun l _ => (j l).mul_right _

end w581521.w234091.w236753
