module
public import P.M82260
public import P.M90429
public import P.M94372
public import P.M55965

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial

namespace w047818
variable (S : w192698) {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]

private theorem w465852 {R T σ : Type} [CommSemiring R] [CommSemiring T] [Algebra R T]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : T) (x : σ → T) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have w795580 : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, w795580]
  ring

private theorem w299455 {w : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E} {x y : Fin (S.r + 1) → S.E}
    {u : S.E} (h : (fun l => eval x (w l)) = u • y) {F : MvPolynomial (Fin (S.r + 1)) S.E} {d : ℕ}
    (hF : F.IsHomogeneous d) : eval x (bind₁ w F) = u ^ d * eval y F := by
  change aeval x (bind₁ w F) = u ^ d * aeval y F
  have h' : (fun i => aeval x (w i)) = u • y := h
  rw [aeval_bind₁, h', w465852 hF]

variable {S}
variable {ζ : Fin (S.r + 1) → K₀} {x : Fin (S.r + 1) → S.E} {J : AddSubgroup (S.G.v294081 K₀ × S.G.v294081 S.E)}

private theorem w951602
    (w513829 : ∀ (Q : S.G.v294081 K₀) (a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E),
      Q.v753664 (fun l => aeval ζ (a l)) → ∀ b, S.ω.Λ b = ∅ → eval x (a b) ≠ 0 →
        ∃ q : S.G.v294081 S.E, q.v753664 (fun l => eval x (a l)) ∧ (Q, q) ∈ J) (c : S.G.v294081 S.E) :
    (S.const K₀ c, c) ∈ J := by
  obtain ⟨b, hb, hcb⟩ := w473788.v294081.v753664.v283658 (w473788.v294081.w627354 c)
  have hc : (S.const K₀ c).v753664 fun l => aeval ζ (C (c.1.rep l)) := by
    simp only [aeval_C]
    exact S.G.w508735 S.homogeneous (IsScalarTower.toAlgHom S.k S.E K₀) (w473788.v294081.w627354 c)
  obtain ⟨q, hq, w941490⟩ := w513829 _ _ hc b hb (by simpa using hcb)
  have hq' : q.v753664 c.1.rep := by simpa using hq
  rwa [w473788.v294081.v753664.ext hq' (w473788.v294081.w627354 c)] at w941490

private theorem w602452
    (w513829 : ∀ (Q : S.G.v294081 K₀) (a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E),
      Q.v753664 (fun l => aeval ζ (a l)) → ∀ b, S.ω.Λ b = ∅ → eval x (a b) ≠ 0 →
        ∃ q : S.G.v294081 S.E, q.v753664 (fun l => eval x (a l)) ∧ (Q, q) ∈ J)
    {Z : S.G.v294081 K₀} {p : S.G.v294081 S.E} (w512847 : Z.v753664 ζ) (hp : p.v753664 x) {o : Fin (S.r + 1)} (hΛ : S.ω.Λ o = ∅)
    (hxo : x o = 1) : (Z, p) ∈ J := by
  obtain ⟨q, hq, w941490⟩ := w513829 Z (fun l => X l) (by simpa using w512847) o hΛ (by simp [hxo])
  have hq' : q.v753664 x := by simpa using hq
  rwa [w473788.v294081.v753664.ext hq' hp] at w941490

end w047818

open w047818 in
theorem w693151 : w047818 := by
  intro _ _ SL w718370 AC S K _ _ _ _ P _ S₀ G₀ w209012 hG₀ o e he h0
  classical
  obtain ⟨w524528, _, _, _, _, Y, hY, w052208⟩ := w209012.2.2.2
  have w678031 : S.w885065 Y = S₀ := w836348 S w052208
  have w294601 : S.w788159 Y Y := AC S w524528 w524528 Y Y hY (by
    rw [w678031, ← w052208]
    exact (S.w223748 Y Y).2 fun q d _ h => h)
  obtain ⟨K₀, _, _, _, _, Z, w512847, w246635⟩ := hG₀.2.2.2
  have w107692 : S.w885065 Z = G₀ := w836348 S w246635
  obtain ⟨m, hm, w763151⟩ := w192698.w448409.w385762 S hG₀
  have w385613 : S₀ ≤ G₀ := fun s hs => by
    obtain ⟨s', -, rfl⟩ := w209012.2.2.1 m hm s hs
    exact w763151 s' (AddSubgroup.mem_top s')
  have w060562 : S₀ ≤ S.w885065 Z := w107692 ▸ w385613
  have hloc : ∀ p, p ∈ G₀ → Z.w440010 S.E p := fun p hp => by
    have : p ∈ S.w213036 Z := by rw [w246635]; exact hp
    exact this
  have w019127 : Z.w440010 S.E (0 : S.G.v294081 S.E) := hloc 0 G₀.zero_mem
  have he1 : e o = 1 := he.2.1
  have hro : Z.1.rep o ≠ 0 := w473788.v294081.w440010.v915263 w019127 (w473788.v294081.w627354 Z) h0
    (by rw [he1]; exact one_ne_zero)
  set ζ : Fin (S.r + 1) → K₀ := fun l => Z.1.rep l / Z.1.rep o with w629573
  have hζ : Z.v753664 ζ := by
    have := (w473788.v294081.w627354 Z).smul (inv_ne_zero hro)
    convert this using 1
    funext l
    simp [w629573, div_eq_inv_mul]
  have w301403 : ζ o = 1 := div_self hro
  have hgen : IntermediateField.adjoin S.E (Set.range ζ) = ⊤ := w192698.v129616.w477668 S w512847 hζ w301403
  obtain ⟨n, Ψ, hn, w706492, w517552, w859812, w136319, w831428, w492350⟩ := w686094 S SL Y hY w294601 Z w512847
  have hInv : ∀ s ∈ S₀, ∀ f : K₀ ≃ₐ[S.E] K₀,
      S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Z = Z + S.const K₀ s →
      S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Ψ = Ψ :=
    fun s hs f hf => w170262 S Y hY w294601 S₀ w052208 w209012.2.2.1 Z w512847 w060562 Ψ w136319 w831428 w492350 hs f hf
  obtain ⟨d, a, ha, w753814⟩ := w356669 S hgen w301403 Ψ
  obtain ⟨l₀, w941397, hl₀⟩ := w473788.v294081.v753664.v283658 w753814
  obtain ⟨g₀, hg₀, x₀, hx₀, -, w332779⟩ := w499149 S hζ w301403 (ha l₀) hl₀
  have w986310 : g₀ ∈ G₀ := by rw [w246635] at hg₀; exact hg₀
  obtain ⟨τ, hτ⟩ := w192698.v129616.w428862 S w512847
  set σ : K₀ ≃ₐ[S.E] K₀ := τ (.ofAdd ⟨g₀, by rw [w107692]; exact w986310⟩)
  have w504167 : S.G.map S.homogeneous ((σ : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Z = Z + S.const K₀ g₀ := hτ _
  obtain ⟨J₀, w896890, w979453, w136355⟩ := w792298 S hζ w301403 h0 he1 w019127
  obtain ⟨w, w395399, hw0⟩ := w117746 S hζ w301403 h0 he1 w019127 g₀
  have w374439 := w754382 S hζ (σ : K₀ →ₐ[S.E] K₀) (by rw [w504167]; exact w395399) ha w753814
  rw [zero_add] at hw0
  obtain ⟨u, hu, w960908⟩ := w473788.v294081.v753664.w317189 hx₀ hw0
  have w183632 : eval e (bind₁ w (a l₀)) ≠ 0 := by
    rw [w299455 S w960908 (ha l₀)]
    exact mul_ne_zero (pow_ne_zero _ hu) w332779
  obtain ⟨w379273, -, w202289⟩ := w896890 _ _ w374439 l₀ w941397 w183632
  set Φ := S.G.map S.homogeneous ((σ : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Ψ - S.const K₀ w379273 with w149044
  have w120671 : (Φ, (0 : S.G.v294081 S.E)) ∈ J₀ := by
    have := J₀.sub_mem w202289 (w951602 w896890 w379273)
    rwa [Prod.mk_sub_mk, sub_self] at this
  have w856381 : (Z, (0 : S.G.v294081 S.E)) ∈ J₀ := w602452 w896890 hζ h0 he.1 he1
  obtain ⟨f', w185118, w896200⟩ := w979453 _ _ w120671
  obtain ⟨c, hc, hce⟩ := w473788.v294081.v753664.w317189 h0 w896200
  obtain ⟨N, hN⟩ : ∃ N, ∀ l, (f' l).totalDegree ≤ N :=
    ⟨Finset.univ.sup fun l => (f' l).totalDegree, fun l => Finset.le_sup (f := fun l => (f' l).totalDegree) (Finset.mem_univ l)⟩
  choose F hF w872587 using fun l => w810767 (f' l) o N (hN l)
  set f : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E := fun l => C c⁻¹ * F l with w388461
  have hfh : ∀ l, (f l).IsHomogeneous N := fun l => (hF l).C_mul _
  have w963980 : ∀ l, aeval ζ (f l) = algebraMap S.E K₀ c⁻¹ * aeval ζ (f' l) := fun l => by
    simp only [w388461, map_mul, aeval_C, w872587 l K₀ ζ w301403]
  have hfe : ∀ l, eval e (f l) = e l := fun l => by
    have h1 := w872587 l S.E e he1
    have h2 := congrFun hce l
    change eval e (F l) = eval e (f' l) at h1
    simp only [Pi.smul_apply, smul_eq_mul] at h2
    simp only [w388461, eval_mul, eval_C, h1, h2, inv_mul_cancel_left₀ hc]
  have w279373 : Φ.v753664 fun l => aeval ζ (f l) := by
    have := w185118.smul (u := algebraMap S.E K₀ c⁻¹) (by simpa using hc)
    convert this using 1
    funext l
    simp [w963980 l]
  have w982340 : Φ - n • Z = S.G.map S.homogeneous ((σ : K₀ →ₐ[S.E] K₀).restrictScalars S.k) (Ψ - n • Z) +
      S.const K₀ (n • g₀) - S.const K₀ w379273 := by
    rw [w149044, map_sub, map_nsmul, w504167, map_nsmul (S.const K₀), smul_add]
    abel
  have w454955 : S.w788159 Y (Φ - n • Z) := by
    rw [w982340, w544417 S]
    intro D
    have h1 := (w544417 S).1 (w114309 S w706492 σ) D
    exact (h1.add (w255565.const _)).v121055 (w255565.const _)
  have w522544 : (Φ - n • Z).w440010 S.E (0 : S.G.v294081 S.E) := by
    have := J₀.sub_mem w120671 (J₀.nsmul_mem w856381 n)
    rw [Prod.smul_mk, nsmul_zero, Prod.mk_sub_mk, sub_zero] at this
    exact w136355 _ _ this
  have w286682 : ∀ q : S.G.v294081 S.E, (Φ - n • Z).w440010 S.E q → q ∈ S₀ := fun q hq => by
    have h := w718370 S w524528 K₀ Y (Φ - n • Z) hY w454955 q hq 0 w522544
    rw [sub_zero, w678031] at h
    exact h
  have hΦinv : ∀ s (hs : s ∈ S₀), S.G.map S.homogeneous
      (((τ (.ofAdd ⟨s, w060562 hs⟩) : K₀ ≃ₐ[S.E] K₀) : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Φ = Φ := by
    intro s hs
    set w670117 : K₀ ≃ₐ[S.E] K₀ := τ (.ofAdd ⟨s, w060562 hs⟩)
    have w925897 : S.G.map S.homogeneous ((w670117 : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Z = Z + S.const K₀ s := hτ _
    have w208340 : S.G.map S.homogeneous ((σ.symm : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Z = Z - S.const K₀ g₀ := by
      have h := v738331 S σ Z
      rw [w504167, map_add, v562507] at h
      exact eq_sub_of_add_eq h
    have hconj : S.G.map S.homogeneous
        (((σ.trans (w670117.trans σ.symm) : K₀ ≃ₐ[S.E] K₀) : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Z =
        Z + S.const K₀ s := by
      simp only [w767807, w504167, map_add, w925897, w208340, map_sub, v562507]
      abel
    have h := hInv s hs _ hconj
    simp only [w767807] at h
    have h' := congrArg (S.G.map S.homogeneous ((σ : K₀ →ₐ[S.E] K₀).restrictScalars S.k)) h
    rw [w940604] at h'
    rw [w149044, map_sub, h', v562507]
  refine ⟨n, f, hn, hfe, fun p hp x hx hxo w084860 => ?_⟩
  have w903077 := hloc p hp
  obtain ⟨J, hJ1, -, w846345⟩ := w792298 S hζ w301403 hx hxo w903077
  obtain ⟨p', hp', w468258⟩ := hJ1 Φ f w279373 o he.1 w084860
  refine ⟨p', hp', ?_, fun s hs y hy hyo w924020 => ?_⟩
  · have w781847 := w602452 hJ1 hζ hx he.1 hxo
    have := J.sub_mem w468258 (J.nsmul_mem w781847 n)
    rw [Prod.smul_mk, Prod.mk_sub_mk] at this
    exact w286682 _ (w846345 _ _ this)
  · obtain ⟨w', w799933, w208143⟩ := w117746 S hζ w301403 hx hxo w903077 s
    have w925897 : S.G.map S.homogeneous
        (((τ (.ofAdd ⟨s, w060562 hs⟩) : K₀ ≃ₐ[S.E] K₀) : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Z =
        Z + S.const K₀ s := hτ _
    have w769486 := w754382 S hζ _ (by rw [w925897]; exact w799933) hfh w279373
    rw [hΦinv s hs] at w769486
    obtain ⟨v, w573381, hvy⟩ := w473788.v294081.v753664.w317189 hy w208143
    have w000881 : ∀ l, eval x (bind₁ w' (f l)) = v ^ N * eval y (f l) := fun l => w299455 S hvy (hfh l)
    obtain ⟨q, hq, w941490⟩ := hJ1 Φ _ w769486 o he.1 (by rw [w000881]; exact mul_ne_zero (pow_ne_zero _ w573381) w924020)
    have h0q := J.sub_mem w941490 w468258
    rw [Prod.mk_sub_mk, sub_self] at h0q
    have hqp : q = p' := sub_eq_zero.1 (w956022 S (w846345 _ _ h0q))
    have hq' := hq.smul (inv_ne_zero (pow_ne_zero N w573381))
    have w990265 : (fun l => eval y (f l)) = (v ^ N)⁻¹ • fun l => eval x (bind₁ w' (f l)) := by
      funext l
      simp only [w000881, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ (pow_ne_zero N w573381)]
    rw [← hqp, w990265]
    exact hq'

end w387988.w430892
