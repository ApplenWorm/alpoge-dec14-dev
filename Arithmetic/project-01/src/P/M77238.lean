import P.M42459
set_option autoImplicit false

noncomputable section
namespace w249175.P.w922584
open w217432 w239205.T w242173.K w123946 w892023 w357067 w357067.w664428 Matrix Module
variable {g h : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {W : Matrix (Fin h) (Fin h) ℂ}
theorem w356776 {Z : Type} [AddCommGroup Z] [Module ℝ Z] {f f' : V (Fin g) →ₗ[ℝ] Z} (e : ∀ a, f (v382633 a) = f' (v382633 a)) : f = f' :=
  LinearMap.ext (w105871 (p := fun x => f x = f' x) (by rw [map_zero, map_zero]) (fun x y a b => by rw [map_add, map_add, a, b]) fun t a => by rw [map_smul, map_smul, e])
theorem w699337 {Z : Type} [AddCommGroup Z] [Module ℚ Z] {f f' : w811617 (Fin g) →ₗ[ℚ] Z} {m : ℕ} (m0 : m ≠ 0) (e : ∀ a ∈ w829584 (Fin g), f (m • a) = f' (m • a)) : f = f' := by
  have e' : ∀ a ∈ w829584 (Fin g), f a = f' a := fun a q => smul_right_injective Z (Nat.cast_ne_zero (R := ℚ).2 m0) (by
    simpa only [map_nsmul, Nat.cast_smul_eq_nsmul] using e a q)
  have u : ∀ i : Fin g, Pi.single i (1 : ℚ) ∈ AddSubgroup.pi Set.univ fun _ : Fin g => AddSubgroup.zmultiples (1 : ℚ) := fun i k _ => by
    rw [Pi.single_apply]
    split_ifs
    exacts [AddSubgroup.mem_zmultiples 1, (AddSubgroup.zmultiples (1 : ℚ)).zero_mem]
  exact LinearMap.prod_ext (LinearMap.pi_ext' fun i => LinearMap.ext_ring (e' (Pi.single i 1, 0) (AddSubgroup.mem_prod.2 ⟨u i, AddSubgroup.zero_mem _⟩)))
    (LinearMap.pi_ext' fun i => LinearMap.ext_ring (e' (0, Pi.single i 1) (AddSubgroup.mem_prod.2 ⟨AddSubgroup.zero_mem _, u i⟩)))
def w747341 (g : ℕ) : V (Fin g) →ₗ[ℝ] V (Fin g) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ sym (fun _ _ _ => by simp [sym]; ring) (fun _ _ _ => by simp [sym]; ring) (fun _ _ _ => by simp [sym]; ring) fun _ _ _ => by simp [sym]; ring
theorem v122109 (hW : w421579 W) : w179820 W W 1 .id := by
  obtain ⟨P, J, j, t⟩ := w139339 hW
  refine ⟨1, fun a => (one_mulVec _).symm, fun a a' b b' _ p q => ?_⟩
  rw [one_mulVec, ← t.p, ← t.p] at p q
  rw [P.injective p, P.injective q, Nat.cast_one, one_mul]
theorem w750059 (w976298 : w421579 Ω) (hW : w421579 W) {ψ : w811617 (Fin g) →ₗ[ℚ] w811617 (Fin h)} (l : w270328 Ω W ψ) (i : ∀ a b, w419095 (ψ a) (ψ b) = w419095 a b) {C : ℕ} {y : w811617 (Fin h) →ₗ[ℚ] w811617 (Fin h)}
    (s : w179820 W W C y) : w179820 Ω W C (y ∘ₗ ψ) := by
  obtain ⟨P, J, j, t⟩ := w139339 w976298
  obtain ⟨P', J', j', t'⟩ := w139339 hW
  obtain ⟨N, hN⟩ := l
  obtain ⟨M, hM, s⟩ := s
  obtain ⟨ψ', e, -⟩ := w126361 ψ
  have e1 : ∀ x, w443008 W (ψ' x) = N *ᵥ w443008 Ω x := fun x => by
    rw [← t.p, ← t'.p]
    exact LinearMap.congr_fun (w356776 (f := P'.toLinearMap ∘ₗ ψ') (f' := N.mulVecLin.restrictScalars ℝ ∘ₗ P.toLinearMap) fun a =>
      show P' (ψ' (v382633 a)) = N *ᵥ P (v382633 a) by rw [e, t.p, t'.p, hN]) x
  have e2 : ∀ x z, sym (ψ' x) (ψ' z) = sym x z := fun x z => LinearMap.congr_fun₂ (w356776 (f := (w747341 h).compl₁₂ ψ' ψ') (f' := w747341 g) fun a => w356776 fun b =>
    show sym (ψ' (v382633 a)) (ψ' (v382633 b)) = sym (v382633 a) (v382633 b) by rw [e, e, w134848, w134848, i]) x z
  refine ⟨M * N, fun a => by rw [LinearMap.comp_apply, hM, hN, mulVec_mulVec], fun a a' b b' o p q => ?_⟩
  rw [← e2 a' a]
  exact s _ _ b b' (by rw [e1, e1, o, mulVec_smul]) (by rw [e1, p, mulVec_mulVec]) (by rw [e1, q, mulVec_mulVec])
theorem v308409 {ι : Type} [Fintype ι] [DecidableEq ι] (w976298 : w421579 Ω) (hW : w421579 W) {φ : ι → w811617 (Fin h) →ₗ[ℚ] w811617 (Fin g)} {l : ℕ} (iso : v463352 W Ω φ l) (on : ∀ x : ι → w811617 (Fin g), ∃ a, ∀ i, φ i a = x i) :
    ∃ ψ : ι → w811617 (Fin g) →ₗ[ℚ] w811617 (Fin h), (∀ i k a, φ k (ψ i a) = (Pi.single i a : ι → w811617 (Fin g)) k) ∧ (∀ b, b = ∑ i, ψ i (φ i b)) ∧
      ∀ i, w270328 Ω W (ψ i) ∧ ∀ a b, w419095 (ψ i a) (ψ i b) = w419095 a b := by
  obtain ⟨P, J, j, t⟩ := w139339 w976298
  obtain ⟨P', J', j', t'⟩ := w139339 hW
  have inj : Function.Injective (LinearMap.pi φ) := (injective_iff_map_eq_zero _).2 fun a z => by
    have u : ∀ b, w419095 a b = 0 := fun b => (iso.sum a b).symm.trans (Finset.sum_eq_zero fun i _ => by rw [show φ i a = 0 from congrFun z i]; simp [w419095])
    exact Prod.ext (dotProduct_self_eq_zero.1 (by simpa [w419095] using u (0, a.1))) (dotProduct_self_eq_zero.1 (by simpa [w419095] using u (a.2, 0)))
  obtain ⟨E, hE⟩ : ∃ E : w811617 (Fin h) ≃ₗ[ℚ] (ι → w811617 (Fin g)), ∀ a i, E a i = φ i a :=
    ⟨.ofBijective (LinearMap.pi φ) ⟨inj, fun x => (on x).imp fun _ => funext⟩, fun _ _ => rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ι → w811617 (Fin g) →ₗ[ℚ] w811617 (Fin h), ∀ i a, E (ψ i a) = Pi.single i a :=
    ⟨fun i => E.symm.toLinearMap ∘ₗ LinearMap.single ℚ (fun _ => w811617 (Fin g)) i, fun i a => E.apply_symm_apply _⟩
  have k : ∀ i k a, φ k (ψ i a) = (Pi.single i a : ι → w811617 (Fin g)) k := fun i k a => by rw [← hE, hψ]
  refine ⟨ψ, k, fun b => E.injective ?_, fun i => ⟨(t.v957874 t').2 fun r a => E.injective (funext fun q => ?_), fun a b => ?_⟩⟩
  · simp only [map_sum, hψ, ← hE, Finset.univ_sum_single]
  · rw [hE, hE, (t'.v957874 t).1 (iso.lin q), k, k]
    exact (Pi.apply_single (fun _ => j r) (fun _ => map_zero _) i a q).symm
  · rw [← iso.sum, Finset.sum_eq_single i (fun q _ n => by rw [k, k, Pi.single_eq_of_ne n, Pi.single_eq_of_ne n]; simp [w419095]) (by simp), k, k, Pi.single_eq_same, Pi.single_eq_same]
theorem w451849 {ψ : w811617 (Fin g) →ₗ[ℚ] w811617 (Fin h)} {a : w811617 (Fin g) →ₗ[ℚ] w811617 (Fin g)} {φ : w811617 (Fin h) →ₗ[ℚ] w811617 (Fin g)} (w976298 : w421579 Ω) (hW : w421579 W) (l : ℕ)
    (p : w270328 Ω W ψ) (q : w270328 Ω Ω a) (r : w270328 W Ω φ) : w270328 W W (ψ ∘ₗ a ∘ₗ (l • φ)) := by
  obtain ⟨P, J, j, t⟩ := w139339 w976298
  obtain ⟨P', J', j', t'⟩ := w139339 hW
  refine (t'.v957874 t').2 fun s b => ?_
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_nsmul, (t'.v957874 t).1 r, (t.v957874 t).1 q, (t.v957874 t').1 p]
theorem v343061 (w976298 : w421579 Ω) (N : Matrix (Fin g) (Fin g) ℂ) {m : ℕ} (m0 : m ≠ 0) (e : ∀ b ∈ w829584 (Fin g), ∀ x, w443008 Ω x = N *ᵥ w443008 Ω (v382633 (m • b)) → ∃ c, x = v382633 c) :
    ∃ a : w811617 (Fin g) →ₗ[ℚ] w811617 (Fin g), ∀ b, w443008 Ω (v382633 (a b)) = N *ᵥ w443008 Ω (v382633 b) := by
  obtain ⟨P, J, j, t⟩ := w139339 w976298
  obtain ⟨r, hr⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℝ).injective)
  have r1 : r 1 = 1 := by simpa using LinearMap.congr_fun hr 1
  obtain ⟨T, hT⟩ : ∃ T : w811617 (Fin g) →ₗ[ℚ] V (Fin g), ∀ b, w443008 Ω (T b) = N *ᵥ w443008 Ω (v382633 b) :=
    ⟨(P.symm.toLinearMap ∘ₗ N.mulVecLin.restrictScalars ℝ ∘ₗ P.toLinearMap).restrictScalars ℚ ∘ₗ w877286, fun b => by
      rw [← t.p, ← t.p]
      exact P.apply_symm_apply _⟩
  have q : w877286 ∘ₗ w550436 r ∘ₗ T = T := w699337 m0 fun b o => by
    obtain ⟨c, u⟩ := e b o _ (hT _)
    have := w984136 r 1 c
    rw [one_smul, r1, one_smul] at this
    rw [LinearMap.comp_apply, LinearMap.comp_apply, u, this]
    rfl
  exact ⟨w550436 r ∘ₗ T, fun b => (congrArg (w443008 Ω) (LinearMap.congr_fun q b)).trans (hT b)⟩
theorem v642264 {x : V (Fin g)} (m : x ∈ w433119 g) : ∃ c, x = v382633 c := by
  have : w433119 g ≤ (w877286 (n := Fin g)).toAddMonoidHom.range := (AddSubgroup.closure_le _).2 (Set.range_subset_iff.2 fun z =>
    ⟨(fun i => z.1 i, fun i => z.2 i), Prod.ext (funext fun i => Rat.cast_intCast (z.1 i)) (funext fun i => Rat.cast_intCast (z.2 i))⟩)
  exact (this m).imp fun _ => Eq.symm
end w249175.P.w922584
