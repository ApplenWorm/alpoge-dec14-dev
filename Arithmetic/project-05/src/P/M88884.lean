module
public import P.M48503
public import P.M60378
public import P.M26066
public import P.M54106
public import P.M94844
public import P.M44924

@[expose] public section

noncomputable section
namespace w387988.w430892.w736963
open MvPolynomial w439130.V.w618655

namespace v306242

variable (S : w192698)

def w809924 (θ : S.k) (a : MvPolynomial (Option (Fin (S.r + 1))) ℤ) : MvPolynomial (Fin (S.r + 1)) S.E :=
  aeval (fun i : Option (Fin (S.r + 1)) => i.elim (C (algebraMap S.k S.E θ)) X) a

theorem w904455 (θ : S.k) {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (z : Fin (S.r + 1) → L) (a : MvPolynomial (Option (Fin (S.r + 1))) ℤ) :
    aeval z (w809924 S θ a) = aeval (fun i => i.elim (algebraMap S.k L θ) z) a := by
  rw [w809924, ← AlgHom.restrictScalars_apply ℤ (aeval z), comp_aeval_apply]
  refine congrArg (fun w => aeval w a) (funext fun i => ?_)
  cases i with
  | none => simp [IsScalarTower.algebraMap_apply S.k S.E L]
  | some l => simp

theorem w277605 {K₀ Ω : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (ι : K₀ →ₐ[S.E] Ω) (P₀ : S.G.v294081 K₀)
    {D : Derivation S.E K₀ K₀} (hD : w243684 (fun U : Derivation S.E K₀ K₀ => S.w911943 U P₀) D)
    {D' : Derivation S.E Ω Ω} (hD' : ∀ c, D' (ι c) = ι (D c)) :
    w243684 (fun V : Derivation S.E Ω Ω => S.w911943 V (S.G.map S.homogeneous (ι.restrictScalars S.k) P₀)) D' := by
  set W := Submodule.span Ω (Set.range fun (U : Derivation S.E K₀ K₀) (_ : Unit) a => ι (S.w911943 U P₀ a))
  have key : ∀ v ∈ W, (fun i a => D' (v i a)) ∈ W := by
    intro v w573381
    induction w573381 using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨U, rfl⟩ := hx
      obtain ⟨U', hU'⟩ := hD U
      refine Submodule.subset_span ⟨U', funext fun _ => funext fun a => ?_⟩
      rw [hD']
      exact congrArg ι (congrFun hU' a).symm
    | zero =>
      convert W.zero_mem using 1
      funext i a
      simp
    | add x y _ _ hx hy =>
      convert W.add_mem hx hy using 1
      funext i a
      simp
    | smul c x hxW hx =>
      convert W.add_mem (W.smul_mem c hx) (W.smul_mem (D' c) hxW) using 1
      funext i a
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Derivation.leibniz]
      ring
  intro V
  have hV : (fun _ : Unit => S.w911943 V (S.G.map S.homogeneous (ι.restrictScalars S.k) P₀)) ∈ W :=
    (S.w252547 ι (fun _ : Unit => P₀) _).1 ⟨V, fun _ => rfl⟩
  obtain ⟨V', hV'⟩ := (S.w252547 ι (fun _ : Unit => P₀) _).2 (key _ hV)
  exact ⟨V', funext fun a => (congrFun (hV' ()) a).symm⟩

end v306242

theorem w692046 (S : w192698) {g : ℕ} {θ : S.k} {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P : S.G.v294081 Ω} {o : Fin (S.r + 1)}
    {ξ : Fin (S.r + 1) → Ω} (C : IntermediateField S.E Ω) (Γ : S.w778601 g θ P o ξ C)
    {H : AddSubgroup (S.G.v294081 S.E)} (hH : H ≤ S.w885065 P) (w157548 : v140306 H)
    {a b : MvPolynomial (Option (Fin (S.r + 1))) ℤ} {f : Ω} (hf : f ∈ C)
    (hab : f * aeval (fun i => i.elim (algebraMap S.k Ω θ) ξ) b = aeval (fun i => i.elim (algebraMap S.k Ω θ) ξ) a)
    {p : S.G.v294081 S.E} {x y : Fin (S.r + 1) → S.E} (hp : p.v753664 x) (hx : w309589 S.E ξ x)
    {s : S.G.v294081 S.E} (hs : s ∈ H) (hy : (p + s).v753664 y) (hyo : y o = 1)
    (hbx : aeval (fun i => i.elim (algebraMap S.k S.E θ) x) b ≠ 0)
    (hby : aeval (fun i => i.elim (algebraMap S.k S.E θ) y) b ≠ 0) :
    aeval (fun i => i.elim (algebraMap S.k S.E θ) x) a / aeval (fun i => i.elim (algebraMap S.k S.E θ) x) b =
      aeval (fun i => i.elim (algebraMap S.k S.E θ) y) a / aeval (fun i => i.elim (algebraMap S.k S.E θ) y) b := by
  classical
  obtain ⟨K₀, P₀, hgen, hP₀⟩ := S.w057218 P
  have w728969 := hgen
  obtain ⟨o', w005195, w374706, w966634, -⟩ := w728969
  have w878639 : P.v753664 fun l => K₀.val (w005195 l) := by
    rw [← hP₀]
    exact S.G.w508735 S.homogeneous (K₀.val.restrictScalars S.k) w966634
  obtain ⟨u, -, w957550⟩ := w878639.w317189 Γ.w994966
  have hu1 : 1 = u * K₀.val (w005195 o) := by
    have h := congrFun w957550 o
    rwa [Γ.w821796.2.1] at h
  have w068797 : w005195 o ≠ 0 := fun h0 => by simp [h0] at hu1
  set w545084 : Fin (S.r + 1) → K₀ := fun l => w005195 l / w005195 o with w337391
  have w315680 : (fun l => K₀.val (w545084 l)) = ξ := by
    funext l
    have h1 : ξ l = u * K₀.val (w005195 l) := congrFun w957550 l
    have w713276 : K₀.val (w005195 o) ≠ 0 := (map_ne_zero _).2 w068797
    rw [w337391, map_div₀, div_eq_iff w713276, h1]
    linear_combination K₀.val (w005195 l) * hu1
  have w161189 : P₀.v753664 w545084 := by
    convert w966634.smul (inv_ne_zero w068797) using 1
    funext l
    simp [w337391, div_eq_inv_mul]
  have w756782 : w545084 o = 1 := div_self w068797
  have hcoe : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, K₀.val (aeval w545084 q) = aeval ξ q := fun q => by
    rw [comp_aeval_apply, w315680]
  set a' := v306242.w809924 S θ a
  set b' := v306242.w809924 S θ b
  have w990943 : aeval ξ b' ≠ 0 := fun h => hbx (by rw [← v306242.w904455]; exact hx _ h)
  have hfab : f = aeval ξ a' / aeval ξ b' := by
    rw [eq_div_iff w990943, v306242.w904455, v306242.w904455]
    exact hab
  set f₀ : K₀ := aeval w545084 a' / aeval w545084 b' with w722475
  have hf₀ : K₀.val f₀ = f := by rw [w722475, map_div₀, hcoe, hcoe, hfab]
  obtain ⟨CK, hN, hCK⟩ :=
    w196361.w348672 (k := S.k) (ω := S.ω) (E := S.E) (K := K₀) S.closed w374706
  have w863052 : ∀ U : Derivation S.E K₀ K₀, S.w911943 U P₀ = w196361.w594367 (E := S.E) S.ω o' w005195 U :=
    fun U => funext fun a => S.G.w326862 S.homogeneous a _ w966634 w374706
  have w225853 : ∀ D : Derivation S.E K₀ K₀,
      w243684 (w196361.w594367 (E := S.E) S.ω o' w005195) D → D f₀ = 0 := by
    intro D hD
    have w675665 : w243684 (fun U : Derivation S.E K₀ K₀ => S.w911943 U P₀) D := by
      intro U
      obtain ⟨U', hU'⟩ := hD U
      exact ⟨U', by simpa only [w863052] using hU'⟩
    obtain ⟨D', hD'⟩ := w671996.w924966 (E := S.E) (C := K₀) (K := Ω) D
    have hst := v306242.w277605 S K₀.val P₀ w675665 (D' := D') fun c => hD' c
    rw [hP₀] at hst
    have hu : ∀ i, D' (algebraMap C Ω (Γ.u i)) = 0 := (Γ.stationary D').1 hst
    have w819175 : D' f = 0 :=
      w671996.w715105 (D'.restrictScalars ℚ)
        (by rintro _ ⟨j, rfl⟩; exact hu j) ((Γ.closure f).1 ⟨⟨f, hf⟩, rfl⟩)
    have h1 := hD' f₀
    rw [show algebraMap K₀ Ω f₀ = K₀.val f₀ from rfl, hf₀, w819175] at h1
    exact (algebraMap K₀ Ω).injective (h1.symm.trans (map_zero _).symm)
  have w111261 : f₀ ∈ CK := hCK f₀ w225853
  have hstab : S.w885065 P = S.w885065 P₀ := by
    rw [← hP₀, w192698.w885065, w192698.w885065, S.w052213]
  have hHs : H ≤ S.w885065 P₀ := hstab ▸ hH
  obtain ⟨T, hT⟩ := w192698.v129616.w428862 S hgen
  set τ : K₀ →ₐ[S.E] K₀ := (T (.ofAdd ⟨s, hHs hs⟩) : K₀ →ₐ[S.E] K₀)
  have hτ : S.G.map S.homogeneous (τ.restrictScalars S.k) P₀ = P₀ + S.const K₀ s := hT ⟨s, hHs hs⟩
  have w475834 : τ f₀ = f₀ :=
    w404762.w257845 S hgen hHs w157548 w374706 w966634 CK hN hs τ hτ f₀ w111261
  have hrel : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval w545084 q = 0 → eval x q = 0 := fun q hq => by
    rw [← aeval_eq_eval]
    exact hx q (by rw [← hcoe, hq, map_zero])
  have w393885 : eval x b' ≠ 0 := by rwa [← aeval_eq_eval, v306242.w904455]
  have w683830 : eval y b' ≠ 0 := by rwa [← aeval_eq_eval, v306242.w904455]
  have key := w404762.w390175 S w161189 w756782 τ hτ w475834 hp hrel hy hyo w393885 w683830
  simp only [← aeval_eq_eval, a', b', v306242.w904455] at key
  exact key

end w387988.w430892.w736963
