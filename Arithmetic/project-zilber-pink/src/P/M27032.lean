import P.M57990
import P.M78199
import P.M25832

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w837530.w802580
open Matrix Complex w581521 w175273 Filter Topology w175273.w892357 w175273.L w175273.w129794
open w810138.F (w357546)
open w810138.w468798 (v017302)
open w228282 (co w833695)
open w228282.w468798 (w370598 w719675)
open MvPolynomial (eval aeval)
open w299695 (w042895)
theorem w668422 (he : ∀ R, ∃ h, w399838.K.w415322.v268372 ℂ R h) (fill : w810138.w666576) {G : v783488.w207321} {m : Type} [Fintype m] (U : v783488.w369767 G m) {P} (zc : v783488.w067645 U P)
    (hc : IsPreconnected U.Ω) {v₀} (m₀ : v₀ ∈ U.Ω) {Ψ} (t : v783488.w733139 U Ψ) : ∃ c, ∀ φ, w265173 U.Ω U.x Ψ φ → ∀ v ∈ U.Ω, φ v ≠ 0 →
      ∃ R : MvPolynomial m ℂ, R.totalDegree ≤ c ∧ eval (U.x v) R ≠ 0 ∧ ∀ v' ∈ U.Ω, φ v' = 0 → eval (U.x v') R = 0 := by
  have cl : ∀ φ, w265173 U.Ω U.x Ψ φ → ∃ P' : Ideal (MvPolynomial (Option m) ℂ), P'.IsPrime ∧
      MvPolynomial.zeroLocus ℂ P' = Set.range (w249888 (U.Ω.domRestrict U.x) (U.Ω.domRestrict φ)) := fun φ ⟨p1, p2, C, w042049⟩ => by
    obtain ⟨U', -, u1, w780697, P', u, w991243⟩ := v783488.P.w279251 fill G _ U P U.Γ φ zc hc le_rfl (by rw [Subgroup.subgroupOf_self]; infer_instance) p1
      (fun γ u v m => p2 v m _ (U.w050415 γ u v m).1 (U.w050415 γ u v m).2.symm) fun β xl => w886627.1 (w222813
        ((ex v512875).smul_mem (w886627.2 (t β xl)) (C : ℂ)) fun u _ m => (w042049 _ (xl.2.1 m)).trans (by
          rw [Pi.smul_apply, norm_smul, norm_real]; gcongr; exact le_abs_self C))
    exact ⟨P', u, by rw [w991243, u1, w780697, Set.image_eq_range]; rfl⟩
  have off : ∀ φ, w265173 U.Ω U.x Ψ φ → ∀ s (v : U.Ω), φ v ≠ s → w249888 (U.Ω.domRestrict U.x) (fun _ => s) v ∉
      Set.range (w249888 (U.Ω.domRestrict U.x) (U.Ω.domRestrict φ)) := fun φ p s v n ⟨v', e⟩ =>
    n ((p.2.1 _ v'.2 _ v.2 (funext fun j => congrFun e (some j))).trans (congrFun e none))
  obtain ⟨N, r⟩ := w317477 U.isOpen (y := U.x) (Ψ := Ψ) fun φ p => by
    obtain ⟨P', -, e⟩ := cl φ p
    obtain ⟨R, i, n⟩ : ∃ R ∈ P', _ := by
      simpa only [← e, MvPolynomial.mem_zeroLocus_iff, not_forall, exists_prop] using off φ p (φ v₀ + 1) ⟨v₀, m₀⟩ (by simp)
    exact ⟨_, R, le_rfl, fun v => e.ge ⟨v, rfl⟩ R i, _, _, n⟩
  refine (v036057 (U.Ω.domRestrict U.x) he N).imp fun c h φ p v i n => by_contra fun u => ?_
  obtain ⟨P', q, e⟩ := cl φ p
  refine off φ p 0 ⟨v, i⟩ n (h _ P' q e (r φ p) _ fun R d z => by_contra fun w => ?_)
  have ev : ∀ x, eval x (aeval (fun o => Option.elim o 0 MvPolynomial.X) R) = eval (fun o => Option.elim o 0 x) R := fun x =>
    (w228282.w979088 _ _ _).trans (congrArg (eval · R) (funext (Option.rec (map_zero _) fun _ => MvPolynomial.eval_X _)))
  exact u ⟨_, (w399838.K.w415322.w250676 (Option.rec (by simp) fun _ => (MvPolynomial.totalDegree_X _).le) R).trans d, (ev _).trans_ne w,
    fun v' i' y => (ev _).trans (by have := z ⟨v', i'⟩; rw [← y] at this ⊢; exact this)⟩
variable {n g r M : ℕ} {B : w892357 g} {κ : Type} [Fintype κ] {θ : w295602 B.D.n ℝ → κ → ℂ} {D : w194980 n} {μ₀ : w295602 n ℂ} {𝔲 : w228282.Sub r}
  (w109143 : w781405) (fx : w935359) (im : w710694) (h₀ : μ₀ ∈ w715738 D) (e : v200799 D μ₀ r B 𝔲) (a : w481439) (y : w037870) (w807418 : w277387) {Γ : Subgroup (w473129 n)}
  (gp : e.v854328 M Γ) {c w085098 w111452} (w113447 : w228282.w767388 g M c w085098) (b : B.D.Base M θ w111452) (k : ℕ) (s : Finset (w295602 n ℚ)) {G : v783488.w207321} {Φ π}
  (h : w141995 M (e.σ '' v202846 D μ₀) G Φ π)
include w109143 fx im h₀ a y w807418 gp w113447 b h in
theorem w884787 (he : ∀ R, ∃ h, w399838.K.w415322.v268372 ℂ R h) (w965372 : w048350) (M0 : 0 < M) {𝒯} (w457948 : w810138.F.v827334 (B.X r) (w228768 (co M) θ) 𝒯)
    (w743629 : w810138.F.w989219 (B.X r) (w357546 (w228768 (co M) θ)) (w059429 M (e.σ '' v202846 D μ₀))) : ∀ᶠ d in atTop, ∀ f : w295602 n ℚ → w196953 D μ₀ → ℂ,
      (∀ χ ∈ s, w232148 D μ₀ Γ k χ (f χ)) → ∀ p F, w012146 D μ₀ p F → ∑ χ ∈ s, f χ F ≠ 0 → ∃ P, w042895 Set.univ d P ∧
        eval (w228768 (co M) θ (e.σ p)) P ≠ 0 ∧ ∀ μ F, w012146 D μ₀ μ F → ∑ χ ∈ s, f χ F = 0 → eval (w228768 (co M) θ (e.σ μ)) P = 0 := by
  have X := fun μ m => h.im.2 ⟨μ, m, rfl⟩
  refine (eventually_all.2 fun c₀ => eventually_all.2 fun 𝒰 => eventually_imp_distrib_left.2 fun
    ⟨c0, U, o, p₀, m₀, w737203⟩ => ?_).mono fun d (u : ∀ c₀ 𝒰, (c₀ ∈ 𝒰 ∧ ∃ U, Loc θ Φ c₀ 𝒰 U ∧ ∃ p ∈ v202846 D μ₀, e.σ p ∈ w370598 (B.X r) (w228768 (co M) θ) 𝒰) →
      ∀ f, _ → ∀ p F, _ → _ → e.σ p ∈ w370598 (B.X r) (w228768 (co M) θ) 𝒰 → _) f f1 p F m z =>
        let ⟨c₀, 𝒰, c0, w613781, un⟩ := w405995 a y w965372 M0 w113447 b w457948 (X p m.1)
        u c₀ 𝒰 ⟨c0, (un _ G Φ π h w743629).imp fun _ o => ⟨o, p, m.1, w613781⟩⟩ f f1 p F m z w613781
  have g1 : ∀ μ ∈ v202846 D μ₀, e.σ μ ∈ w370598 (B.X r) (w228768 (co M) θ) 𝒰 → ∃ v ∈ U.Ω, Φ v = e.σ μ ∧ U.x v = w719675 (w228768 (co M) θ) c₀ 𝒰 (e.σ μ) :=
    fun μ m i => let ⟨v, l, l'⟩ := h.im.1.ge ⟨μ, m, rfl⟩
      ⟨v, o.om.ge ⟨l, l'.symm.subst (motive := (· ∈ _)) i⟩, l', (congrFun o.x v).trans (congrArg _ l')⟩
  obtain ⟨v₀, n₀, -⟩ := g1 p₀ m₀ w737203
  obtain ⟨P, zc⟩ := o.w131620 ⟨v₀, n₀⟩
  obtain ⟨Ψ, t, q⟩ := w339508 w109143 fx im h₀ e a y w807418 gp w113447 b k s h c0 o
  obtain ⟨N, w⟩ := w668422 he a.G.f.w575371 U zc o.conn n₀ t
  refine (eventually_ge_atTop ((1 + 𝒰.card) * (N + 1))).mono fun d l f f1 p F m z w613781 => ?_
  obtain ⟨φ, w087246, w105579⟩ := q f f1
  obtain ⟨v, i, e1, e2⟩ := g1 p m.1 w613781
  obtain ⟨R, r1, r2, w080042⟩ := w φ w087246 v i (mt (w105579 v i p F m e1).1 z)
  obtain ⟨Q, w630743, w367541⟩ := w898183 (B.X r) (w228768 (co M) θ) c0 r1
  refine ⟨Q, ⟨⟨_, l, w630743⟩, fun _ => trivial⟩, (w367541 _ w613781.1).2 ⟨w613781, e2 ▸ r2⟩, fun μ F m z => by_contra fun u => ?_⟩
  obtain ⟨u1, w780697⟩ := (w367541 _ (X μ m.1)).1 u
  obtain ⟨v, i, e1, e2⟩ := g1 μ m.1 u1
  exact w780697 (e2 ▸ w080042 v i ((w105579 v i μ F m e1).2 z))
end w837530.w802580
