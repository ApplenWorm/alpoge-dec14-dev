import P.M87714
import P.M64389

set_option autoImplicit false
noncomputable section
namespace w581521.H.E
open Matrix Complex MvPolynomial w581521.w063846 Filter Topology
open w810138.w250134 (w455416 w377109 v436134 val w059768 w357067 w418758 v827334 v405171 v795985)
open w810138.w527224 (v074912 w965520 w617739 w364621 v132272 w849500 w383030 v166931 w046834 v163401 v132842 w892296)
open w810138.w468798 (v017302)
open w810138.F (v343061)
open w581521.v783488 (w207321 w052118 v996760 w925139 w468274 w177209 w467740 w541248)
open w810138.w527224.R (w671177 w532761 w187736 w665481 w984732 w266338)
variable {D : w063846} {C : D.v410370} {m n m₀ l Y Y' : ℕ} {ζ : ℂ} {I : v167553 C m} {g : w207321} {R : w682678 D g}

theorem w835386 {κ : Type} [Fintype κ] {θ : w295602 D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} {T : Finset κ} (h : T ∈ 𝒯)
    (y : w295602 D.n ℝ) {s : ℂ} (s0 : s ≠ 0) : ∏ c ∈ T, ‖s * θ y c‖ / ‖s • θ y‖ ≤ w987572 D θ 𝒯 y := by
  simp only [norm_mul, norm_smul, mul_div_mul_left _ _ (norm_ne_zero_iff.2 s0)]
  exact Finset.single_le_sum (f := fun T => ∏ c ∈ T, ‖θ y c‖ / ‖θ y‖) (fun _ _ => by positivity) h

variable {L : Type} [Field L] [CharZero L] {T : Fin (n + 1) → L} {ξ : Fin m → L} {J : MvPolynomial (Fin (n + 1)) ℤ}
  {S : Set (w355979 g n m)} {Γ : Subgroup (w467740 g)} (hX : v568754.w444342) (h : w310941 I ζ T ξ Y J R S Γ) {r : ℝ} {y : Fin n → ℂ}
  {β : ℂ → v996760 g (Fin m)} (B : v782116 S r y β)
include h B

theorem w602113 (i : Fin m) : w849500 r y fun u => (β u).2 i := w671177.2
  ⟨fun u hu => analyticAt_pi_iff.1 (analyticAt_snd.comp (B.1 u hu)) i, fun u hu => by
    obtain ⟨-, φ, a, b⟩ := h.w715738 _ (B.2 u hu)
    rw [show w617739 r y u = _ from a, show (β u).2 i = _ from b i]
    exact w810138.w250134.w160371.2 fun O k k' => w810138.w250134.w160371.1 (w532761 φ (h.bas.2 i)) O
      (fun c => by simpa only [w892296] using k (finSuccEquiv n c)) k'⟩
include hX
theorem w032137 (Λ : w046264 C ζ m₀ l Y') (j : Bool) (a : Λ.A) : w849500 r y fun u => Λ.U I.c₀ (R.pt j (β u).1) a := by
  obtain ⟨q, w087246, w105579⟩ := Λ.small I.c₀
  have k := fun u hu => (h.w715738 _ (B.2 u hu)).1.2 j
  exact w671177.2 ⟨fun u hu => AnalyticAt.comp (g := fun v => Λ.U I.c₀ (R.pt j v) a) (w532408 hX R (w131378 h (B.2 u hu)) Λ
    (k u hu).2.1 a) (analyticAt_fst.comp (B.1 u hu)), fun u hu => w810138.w250134.w691011 (w087246.1.map (w059768 _)) (fun c => by
      rw [Polynomial.coeff_map]
      exact w810138.w250134.w713358 _ (fun c => (k u hu).2.2 c ▸ (w671177.1 (w602113 h B _)).2 u hu) _)
    ((Polynomial.eval_map _ _).trans (w105579 _ (k u hu).1 (k u hu).2.1 a))⟩
theorem w670704 {j : Bool} {b : w295602 D.n ℝ} (hb : w977758 D (fun u => R.pt j (β u).1) b) {f : w295602 D.n ℝ → ℂ} (hf : f ∈ D.w414667) :
    Tendsto (fun t : ℝ => f (R.pt j (β (t * Complex.I)).1)) atTop (𝓝 (f b)) :=
  (((hX D).2.1 f hf.1).1 b hb.1).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hb.2, (w984732.eventually w266338).mono fun _ u =>
    ((h.w715738 _ (B.2 _ u)).1.2 j).1⟩)
omit h B

theorem v054060 (w222759 : w878357) (pu : w810138.w527224.w840114) : w719631 := by
  refine fun D C ζ _ m n _ => ⟨0, fun L _ _ _ I T ξ X Y J g R 𝒮 Γ r y k β w443008 M ⟨⟨T₀, hT, A, _, w160042, h1⟩, h2, h3⟩ h P i =>
    ⟨w602113 h (P.w059037 i) _, fun ⟨s, hs, hz⟩ => ?_⟩⟩
  choose a ha using fun j => w187736 pu (w602113 h (P.w059037 i) j)
  have z0 : a I.z = 0 := tendsto_nhds_unique (ha _) (w665481 hz hs)
  have pt := (w984732.eventually w266338).mono fun x u => h.w715738 _ ((P.w059037 i).2 _ u)
  have w425014 : ∀ f f' : MvPolynomial (Fin m) ℤ, aeval ξ f = aeval ξ f' → aeval a f = aeval a f' := fun f f' e =>
    have c : ∀ f : MvPolynomial (Fin m) ℤ, Continuous fun x : Fin m → ℂ => aeval x f := fun f =>
      (continuous_eval (map (algebraMap ℤ ℂ) f)).congr fun _ => eval_map _ _ _
    tendsto_nhds_unique_of_eventuallyEq (((c f).tendsto a).comp (tendsto_pi_nhds.2 ha))
      (((c f').tendsto a).comp (tendsto_pi_nhds.2 ha)) (pt.mono fun x ⟨_, φ, _, b⟩ => by
        have := congrArg (val φ) e
        rwa [w810138.w250134.w921950 φ h.bas.2, w810138.w250134.w921950 φ h.bas.2, ← funext b] at this)
  have r1 : ∀ j b, w977758 D (fun u => R.pt j (β i u).1) b → C.θ 3 b I.c₀ ≠ 0 ∧ v343061 (C.θ 3) I.c₀ b = a ∘ I.u j := fun j b hb => by
    have e : ∀ c, C.θ 3 b c = a (I.u j c) * C.θ 3 b I.c₀ := fun c => tendsto_nhds_unique_of_eventuallyEq
      (w670704 hX h (P.w059037 i) hb ((v381367 C).w499379 c)) ((ha _).mul (w670704 hX h (P.w059037 i) hb ((v381367 C).w499379 _)))
      (pt.mono fun t u => (div_eq_iff (u.1.2 j).2.1).1 ((u.1.2 j).2.2 c).symm)
    have z : C.θ 3 b I.c₀ ≠ 0 := fun z => (v381367 C).model.ne b hb.1 (funext fun c => (e c).trans (z ▸ mul_zero _))
    exact ⟨z, funext fun c => (div_eq_iff z).2 (e c)⟩
  refine ⟨fun t => ?_, fun t e => ?_⟩
  · obtain ⟨c, hc⟩ := w222759 D C
    have : ∀ j, ∃ b, w977758 D (fun u => R.pt j (β i u).1) b := fun j => P.lim i j (P.w560378 i j (by
      have e := w425014 (.X (I.χ j) * ∏ c ∈ T₀, .X (I.u j c)) 1 (by simpa [w160042 t] using h1 j)
      have n0 : ∀ c ∈ T₀, 0 < ‖a (I.u j c)‖ ∧ 0 < ‖a ∘ I.u j‖ := fun c b =>
        have := norm_pos_iff.2 (Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul_eq_one (show a (I.χ j) *
          ∏ c ∈ T₀, a (I.u j c) = 1 by simpa using e)) c b)
        ⟨this, this.trans_le (norm_le_pi_norm (a ∘ I.u j) c)⟩
      have p := Finset.prod_pos fun c b => div_pos (n0 c b).1 (n0 c b).2
      refine ⟨_, ((pt.and ((tendsto_finset_prod T₀ fun c b => (ha (I.u j c)).norm.div (tendsto_pi_nhds.2 fun c =>
        ha (I.u j c)).norm (n0 c b).2.ne').eventually_const_le (half_lt_self p))).mono fun x ⟨u, w⟩ => hc _ (u.1.2 j).1 _
          (abs_nonneg (Real.log _)) ((Real.exp_le_exp.2 (neg_abs_le _)).trans ((Real.exp_log (half_pos p)).trans_le
            (w.trans (le_of_eq_of_le ?_ (w835386 hT _ (inv_ne_zero (u.1.2 j).2.1))))))).frequently⟩
      have e := fun c => ((u.1.2 j).2.2 c).trans (div_eq_inv_mul _ _)
      exact Finset.prod_congr rfl fun c _ => congrArg₂ (‖·‖ / ‖·‖) (e c) (funext e)))
    choose b hb using this
    obtain ⟨κ, e⟩ := w489201 (hb false).1 (hb true).1 (r1 _ _ (hb _)).1 (r1 _ _ (hb _)).1 ((r1 _ _ (hb _)).2.trans
      (.trans (funext fun c => by simpa [z0, sub_eq_zero] using (w425014 (.X (I.u false c) - .X (I.u true c))
        (.X I.z * .X (I.ρ c)) (by simpa using (h2 t).2 c))) (r1 _ _ (hb _)).2.symm))
    exact ⟨κ, _, (r1 _ _ (hb _)).1, hb false, e ▸ hb true⟩
  obtain ⟨b, hb⟩ := P.lim i false e
  obtain ⟨T₁, a1, a2⟩ := (v381367 C).model.w344779 b hb.1
  obtain ⟨c, a3, w560602⟩ := Finset.prod_eq_zero_iff.1 (show ∏ c ∈ T₁, a (I.u false c) = 0 by
    simpa only [map_prod, map_mul, aeval_X, z0, zero_mul] using w425014 (∏ c ∈ T₁, .X (I.u false c)) (.X I.z * .X (I.μ T₁))
      (by simpa using h3 t T₁ a1))
  exact div_ne_zero (Finset.prod_ne_zero_iff.1 a2 c a3) (r1 _ _ hb).1 ((congrFun (r1 _ _ hb).2 c).trans w560602)

end w581521.H.E
