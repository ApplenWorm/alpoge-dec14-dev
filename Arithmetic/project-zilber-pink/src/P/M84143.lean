import P.M33457

set_option autoImplicit false
noncomputable section
namespace w581521.Z.w601201
open Matrix MvPolynomial Filter Topology Metric
variable {s N i : ℕ} {A : w779472 s → Fin s → w779472 s} {p : w779472 s} {f g : w779472 s → ℂ}

theorem v987712 (l l' : List (Fin s)) (f : w779472 s → ℂ) : w080424 A (l ++ l') f = w080424 A l (w080424 A l' f) := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (fun g p => fderiv ℂ g p (A p a)) ih
theorem w602365 (h : f =ᶠ[𝓝 p] g) (l : List (Fin s)) : w080424 A l f =ᶠ[𝓝 p] w080424 A l g := by
  induction l with
  | nil => exact h
  | cons a l ih => exact (ih.fderiv (𝕜 := ℂ)).mono fun x e => DFunLike.congr_fun e _
theorem w464246 (hA : AnalyticAt ℂ A p) (hf : AnalyticAt ℂ f p) (l : List (Fin s)) : AnalyticAt ℂ (w080424 A l f) p := by
  induction l with
  | nil => exact hf
  | cons a l ih => exact (ih.fderiv.contDiffAt.clm_apply (n := ⊤) (analyticAt_pi_iff.1 hA a).contDiffAt).analyticAt
theorem w644468 {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {f : w779472 s → F} (hf : AnalyticAt ℂ f p) :
    ∀ᶠ x in 𝓝 p, DifferentiableAt ℂ f x := hf.eventually_analyticAt.mono fun _ h => h.differentiableAt
theorem v957874 {ι : Type} (T : Finset ι) (c : ι → ℂ) {f : ι → w779472 s → ℂ} (hA : AnalyticAt ℂ A p) (hf : ∀ j ∈ T, AnalyticAt ℂ (f j) p)
    (l : List (Fin s)) : w080424 A l (fun w => ∑ j ∈ T, c j * f j w) =ᶠ[𝓝 p] fun w => ∑ j ∈ T, c j * w080424 A l (f j) w := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    filter_upwards [ih.fderiv (𝕜 := ℂ), (eventually_all_finset T).2 fun j m => w644468 (w464246 hA (hf j m) l)] with x e d
    refine (DFunLike.congr_fun e _).trans ?_
    rw [fderiv_fun_sum fun j m => (d j m).const_mul _, ContinuousLinearMap.sum_apply]
    exact Finset.sum_congr rfl fun j m => by rw [fderiv_const_mul (d j m)]; rfl
theorem add (hA : AnalyticAt ℂ A p) (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p) (l : List (Fin s)) :
    w080424 A l (fun w => f w + g w) p = w080424 A l f p + w080424 A l g p := by
  simpa using (v957874 Finset.univ (fun _ => 1) (f := ![f, g]) hA (by simp [hf, hg]) l).self_of_nhds
theorem w078504 (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p) (a : Fin s) :
    w080424 A [a] (fun w => f w * g w) =ᶠ[𝓝 p] fun w => w080424 A [a] f w * g w + f w * w080424 A [a] g w := by
  filter_upwards [w644468 hf, w644468 hg] with x d e
  show fderiv ℂ (fun w => f w * g w) x (A x a) = fderiv ℂ f x (A x a) * g x + f x * fderiv ℂ g x (A x a)
  rw [fderiv_fun_mul d e, add_comm, mul_comm]; rfl
theorem w310048 (L : w779472 N →L[ℂ] ℂ) (v : w779472 N) : L v = ∑ j, L (Pi.single j 1) * v j := by
  conv_lhs => rw [pi_eq_sum_univ' v, map_sum]
  simp only [map_smul, smul_eq_mul, mul_comm]
theorem v113546 {z : w779472 s → w779472 N} {F : w779472 N → ℂ} (hz : AnalyticAt ℂ z p) (hF : AnalyticAt ℂ F (z p)) (c : w779472 N) (a : Fin s) :
    w080424 A [a] (fun w => F (z w)) =ᶠ[𝓝 p] fun w => ∑ j, w080424 (w739279 N) [j] F (z w) * w080424 A [a] (fun w => z w j - c j) w := by
  filter_upwards [w644468 hz, hz.continuousAt.eventually (w644468 hF)] with x d e
  show fderiv ℂ (F ∘ z) x (A x a) = ∑ j, fderiv ℂ F (z x) (Pi.single j 1) * fderiv ℂ (fun w => z w j - c j) x (A x a)
  rw [fderiv_comp x e d, ContinuousLinearMap.comp_apply, w310048]
  exact Finset.sum_congr rfl fun j _ => by rw [fderiv_sub_const, fderiv_apply d]; rfl
theorem v639631 (hf : AnalyticAt ℂ f p) {l l' : List (Fin s)} (h : l.Perm l') : w080424 (w739279 s) l f =ᶠ[𝓝 p] w080424 (w739279 s) l' f := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact w602365 ih [a]
  | swap a b l =>
    filter_upwards [(w464246 (A := w739279 s) analyticAt_const hf l).eventually_analyticAt] with x e
    have k : ∀ a b, w080424 (w739279 s) (b :: a :: l) f x = fderiv ℂ (fderiv ℂ (w080424 (w739279 s) l f)) x (Pi.single b 1) (Pi.single a 1) :=
      fun a b => (DFunLike.congr_fun (fderiv_clm_apply e.fderiv.differentiableAt (differentiableAt_const (Pi.single a 1)))
        (Pi.single b 1)).trans (by simp)
    rw [k, k]
    exact e.contDiffAt.isSymmSndFDerivAt le_rfl _ _
  | trans _ _ a b => exact a.trans b
variable {x y : ℝ}
theorem w282976 : v579169 A 0 f p x ↔ ‖f p‖ ≤ x :=
  ⟨fun h => h [] le_rfl, fun h l e => by rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.1 e)]; exact h⟩
theorem w675396 : v579169 A (i + 1) f p x ↔ ‖f p‖ ≤ x ∧ ∀ a, v579169 A i (w080424 A [a] f) p x := by
  refine ⟨fun h => ⟨h [] (Nat.zero_le _), fun a l e => v987712 l [a] f ▸ h (l ++ [a]) (by simpa using e)⟩, fun h l e => ?_⟩
  induction l using List.reverseRecOn with
  | nil => exact h.1
  | append_singleton l a _ => rw [v987712]; exact h.2 a l (by simpa using e)
theorem w435358 (e : f =ᶠ[𝓝 p] g) (h : v579169 A i g p x) : v579169 A i f p x := fun l a => by rw [(w602365 e l).self_of_nhds]; exact h l a
theorem w326359 (hA : AnalyticAt ℂ A p) (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p) (a : v579169 A i f p x) (b : v579169 A i g p y) :
    v579169 A i (fun w => f w * g w) p (2 ^ i * (x * y)) := by
  have k : ‖f p * g p‖ ≤ x * y := norm_mul_le_of_le (a [] (Nat.zero_le _)) (b [] (Nat.zero_le _))
  induction i generalizing f g with
  | zero => exact w282976.2 (k.trans_eq (by simp))
  | succ i ih =>
    refine w675396.2 ⟨k.trans (le_mul_of_one_le_left ((norm_nonneg _).trans k) (one_le_pow₀ one_le_two)),
      fun c => w435358 (w078504 hf hg c) fun l e => ?_⟩
    rw [add hA ((w464246 hA hf _).fun_mul hg) (hf.fun_mul (w464246 hA hg _)), pow_succ', mul_assoc, two_mul]
    exact norm_add_le_of_le (ih (w464246 hA hf _) hg ((w675396.1 a).2 c) (fun l e => b l (e.trans i.le_succ))
      (norm_mul_le_of_le (a [c] (by simp)) (b [] (Nat.zero_le _))) l e) (ih hf (w464246 hA hg _) (fun l e => a l (e.trans i.le_succ))
        ((w675396.1 b).2 c) (norm_mul_le_of_le (a [] (Nat.zero_le _)) (b [c] (by simp))) l e)

end w581521.Z.w601201
