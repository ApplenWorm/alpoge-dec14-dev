import P.M84930
import P.M01167
import P.M43448
import P.M08162
import P.M12908
import P.M67937
import P.M77392

set_option autoImplicit false
noncomputable section
namespace w399838.w922160.w374256
open w581521 MvPolynomial w909238 w909238.w927134 w891328 U.v129527 w399838.K
open w810138 (w478944)

theorem w555197 {D : w063846} {κ μ : Type} [Fintype κ] [Fintype μ] {θ : w295602 D.n ℝ → κ → ℂ} (c : v783488.w122178 D) (w464246 : AnalyticOnNhd ℂ (fun v => θ (c.pt v)) c.Ω)
    (li : w141077 c.Ω fun v => θ (c.pt v)) (w614456 : v111648 c.Ω fun v => θ (c.pt v)) {k R : ℕ} {a₀ : μ → MvPolynomial κ ℂ} (w450000 : 0 < k)
    (h : ∀ m, (a₀ m).IsHomogeneous k) (w136914 : v601406 D.X θ fun y => v644959 a₀ (θ y)) (b : w524132 R) (n : Fintype.card κ ≤ R) (n' : Fintype.card μ ≤ R)
    (l : k ≤ R) (y : w671894 R (· ∈ w915899 D.X θ)) (y' : w671894 R (· ∈ w915899 D.X fun y => v644959 a₀ (θ y))) : ∃ a : μ → MvPolynomial κ ℂ,
      (∀ m, (a m).IsHomogeneous k ∧ v071449 (A 90 R) (a m)) ∧ ∀ y ∈ D.X, w478944 (v644959 a₀ (θ y)) (v644959 a (θ y)) := by
  classical
  have w037855 : v601406 c.Ω (fun v => θ (c.pt v)) fun v => v644959 a₀ (θ (c.pt v)) := fun v m =>
    let ⟨u, t, e, P, p1, p2, w042049⟩ := w136914 _ (c.bij.1 v m).1; ⟨u, t, e, P, p1, p2, fun w o => w042049 _ (c.bij.1 w o).1⟩
  obtain ⟨g₀, L⟩ := w341589.w300764 _ κ μ c.Ω _ k a₀ c.op.1 w464246 li w450000 h w037855
  rw [w010538 c θ] at y
  rw [w010538 c fun y => v644959 a₀ (θ y)] at y'
  have z : 0 ∉ w915899 c.Ω fun v => v644959 a₀ (θ (c.pt v)) := fun ⟨v, m, s, s0, e⟩ => smul_ne_zero s0 (w037855 v m).1 e.symm
  obtain ⟨a, a1, a2⟩ := small w038516.w673986 w038516.w345994 b n n' l y y' z g₀ fun γ d g x m =>
    v537254 w623941.w700060 w623941.w609940 c.op.1 c.op.2.2.1 w464246.differentiableOn w614456 w450000 z d g (L _ (g 0 (Metric.mem_ball_self one_pos))) m
  exact ⟨a, a1, fun y m => a2 _ ((w010538 c θ).le (w287393 θ m))⟩
theorem w314679 {B κ ι : Type} [Fintype κ] [Fintype ι] {X : Set B} {η : B → κ → ℂ} {Z : B → ι → ℂ} {R : ℕ} (b : w524132 R) (n : Fintype.card κ ≤ R)
    (n' : Fintype.card ι ≤ R) (h : w671894 R (w547025 X η Z)) : w671894 (A 1 R) (· ∈ w915899 X η) := by
  have : w219439 (w407511 b) (Fintype.card κ) 0 := ⟨n⟩
  have : w219439 (w407511 b) (Fintype.card ι) 0 := ⟨n'⟩
  have : w219439 (w407511 b) R 0 := ⟨le_rfl⟩
  have h1 := w673381.v376620 (s := w407511 b) h
  have h2 := (w673381.ex (T := w864701) (S := fun _ x z => w547025 X η Z (x, z)) (h := h1)).v694194 (S' := fun _ x => x ∈ w915899 X η) fun _ x =>
    ⟨fun ⟨y, m, s, s0, e⟩ => ⟨(1 : ℂ) • Z y, y, m, s, 1, s0, one_ne_zero, Prod.ext e rfl⟩,
      fun ⟨_, y, m, s, _, s0, _, e⟩ => ⟨y, m, s, s0, congrArg Prod.fst e⟩⟩
  exact w078961 b (h := h2)
section
variable {n r M R R' : ℕ} {L : w148367 n} {J J' : Fin n → ℝ} {θ : Fin r → w196953 L J → ℂ} {Λ : Subgroup (GL (Fin n) ℤ)} {ζ : ℂ}
theorem w876625 : w620157 L J θ Λ R ζ ↔ w333690 L (v202846 L J) (w293545 L J) (fun _ => Λ) θ 0 R ζ :=
  ⟨fun h => ⟨h.card, (let ⟨k, a, b, c, e⟩ := h.form
      ⟨k, a, b, fun i => (w727371 L).1 (c i), fun j f hf => e j f ((w727371 L).2 hf)⟩), h.ne, h.sep, h.alg, h.eqn⟩,
   fun ⟨a, ⟨k, b, c, e, g⟩, p, q, s, t⟩ =>
    ⟨a, ⟨k, b, c, fun i => (w727371 L).2 (e i), fun j f hf => g j f ((w727371 L).1 hf)⟩, p, q, s, t⟩⟩
theorem w603052 : w620157 L J θ (w499190 L J M) R ζ ↔ v827334 L J θ M R ζ :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩⟩
theorem w072477 (h : w620157 L J θ Λ R ζ) (l : R ≤ R') : w620157 L J θ Λ R' ζ :=
  have s : ∀ {σ} {P : MvPolynomial σ ℤ}, w117227 R P → w117227 R' P := fun u => ⟨u.1.trans l, fun m => (u.2 m).trans (Nat.cast_le.2 l)⟩
  ⟨h.card.trans l, h.form.imp fun _ u => ⟨u.1, u.2.1.trans l, u.2.2⟩, h.ne, h.sep, h.alg.imp fun _ u => ⟨u.1, s u.2.1, u.2.2⟩,
    h.eqn.imp fun _ u => u.imp fun _ u => ⟨fun P m => s (u.1 P m), u.2⟩⟩
theorem w420935 (m : J ∈ v202846 L J') (h : w620157 L J θ Λ R ζ) : ∃ θ', w620157 L J' θ' Λ R ζ ∧ v439092 L J' θ' = v439092 L J θ := by
  obtain ⟨θ', p, q⟩ : ∃ θ', w333690 L (v202846 L J') (w293545 L J') (fun _ => Λ) θ' 0 R ζ ∧
      w500268 L (v202846 L J') (w293545 L J') θ' = w500268 L (v202846 L J) (w293545 L J) θ := by
    rw [← w126603 L m, ← w082110 L m]
    exact ⟨θ, w876625.1 h, rfl⟩
  exact ⟨θ', w876625.2 p, q⟩
end
theorem v498322 {G : Type} [Group G] {Γ Λ : Subgroup G} {T : Finset G} (h : ∀ γ ∈ Λ, ∃ t ∈ T, t⁻¹ * γ ∈ Γ) :
    Γ.relIndex Λ ≠ 0 ∧ Γ.relIndex Λ ≤ T.card := by
  choose t t1 t2 using fun q : Λ ⧸ Γ.subgroupOf Λ => h _ q.out.2
  have i : Function.Injective fun q => (⟨t q, t1 q⟩ : T) := fun q q' e => by
    have := mul_mem (inv_mem (t2 q)) (t2 q')
    rw [← show t q = t q' from congrArg Subtype.val e, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this
    exact (QuotientGroup.out_eq' q).symm.trans (((QuotientGroup.eq (s := Γ.subgroupOf Λ) (a := q.out) (b := q'.out)).2 this).trans (QuotientGroup.out_eq' q'))
  have := Finite.of_injective _ i
  exact ⟨Nat.card_pos.ne', (Nat.card_le_card_of_injective _ i).trans_eq (Nat.card_eq_finsetCard T)⟩
theorem v481252 {n r : ℕ} {L : w148367 n} {J J' : Fin n → ℝ} (m : J' ∈ v202846 L J) (Θ : Fin r → w196953 L J → ℂ) : ∃ w223361 : Fin r → w196953 L J' → ℂ,
    (∀ Λ R ζ, w620157 L J' w223361 Λ R ζ ↔ w620157 L J Θ Λ R ζ) ∧ ∀ Λ M R, v033979 L J' w223361 Λ M R → v033979 L J Θ Λ M R := by
  obtain ⟨w223361, p, q⟩ : ∃ w223361, w500268 L (v202846 L J') (w293545 L J') w223361 = w500268 L (v202846 L J) (w293545 L J) Θ ∧ ∀ Λ R ζ,
      w333690 L (v202846 L J') (w293545 L J') (fun _ => Λ) w223361 0 R ζ ↔ w333690 L (v202846 L J) (w293545 L J) (fun _ => Λ) Θ 0 R ζ := by
    rw [w126603 L m, w082110 L m]
    exact ⟨Θ, rfl, fun _ _ _ => .rfl⟩
  replace p : v439092 L J' w223361 = v439092 L J Θ := p
  have k := fun Λ R ζ => w876625.trans ((q Λ R ζ).trans w876625.symm)
  refine ⟨w223361, k, fun Λ M R ⟨r, θ, ξ, 𝒬, a, b, c, d⟩ => ?_⟩
  obtain ⟨θ', c1, c2⟩ := w420935 m (w603052.2 b)
  rw [w085445 (w126603 L m)] at c1
  exact ⟨r, θ', ξ, 𝒬, (k ..).1 a, w603052.1 c1, c, fun y u => by rw [← p, c2]; exact d y ((w126603 L m).ge u)⟩

end w399838.w922160.w374256
