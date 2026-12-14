import P.M06464

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w926680.w682902
open Matrix Complex Filter Topology Metric w581521.L w581521.w964983.Y w581521.Z.w384949
open w581521.N (v298013 w165337)
open w581521.N.w019269 (w508730 w863079 w356276 w165106 v449048 w402188)
open w581521.w964983 (v930430 w731612 v276258 v376252)
open w581521.w964983.P (w350410 w611667)
open w581521.v783488 (w122178)
variable {D : w063846} {ψ : w295602 D.n ℝ → ℂ} {k : ℕ} {x : w295602 D.n ℝ} {Z Z' n : w295602 D.n ℂ} {P c S : ℝ} {𝒲 : Submodule ℂ (w295602 D.n ℂ)}

variable (ψ k x Z) in
def val : ℂ := ψ (w007744 x (D.e2 Z)) / D.w825404 (D.e2 Z) x ^ k
variable (x Z) in
def v364617 : Prop := ∃ y, w165337 D (D.e2 Z) x y
variable (𝒲) in
def Ab : Prop := ∀ Z ∈ 𝒲, ∀ Z' ∈ 𝒲, ad D.L ℂ Z * ad D.L ℂ Z' = ad D.L ℂ Z' * ad D.L ℂ Z ∧
  ∀ Z'' ∈ 𝒲, ad D.L ℂ Z * ad D.L ℂ Z' * ad D.L ℂ Z'' = 0
theorem Ab.v905798 (h : Ab 𝒲) (m : Z ∈ 𝒲) : v298013 D (D.e2 Z) := (w337615 D).1 _ ((pow_three' _).trans ((h Z m Z m).2 Z m))
theorem Ab.add (h : Ab 𝒲) (m : Z ∈ 𝒲) (m' : Z' ∈ 𝒲) : D.e2 (Z + Z') = D.e2 Z * D.e2 Z' := by
  have h1 := (h Z m Z m).2 Z' m'
  have h2 := (h Z m Z' m').2 Z' m'
  have h3 := (h Z' m' Z m).1
  rw [w063846.e2, w063846.e2, w063846.e2, w512220]
  generalize ad D.L ℂ Z = A at h1 h2 h3 ⊢
  generalize ad D.L ℂ Z' = B at h1 h2 h3 ⊢
  simp only [sq, mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, ← mul_assoc, h1, h2, h3, zero_mul, smul_zero]
  module
theorem w254398 (hx : x ∈ D.X) : v364617 x 0 := ⟨x, by rw [w043041]; exact N.w019269.w005828 hx⟩
variable (ψ k P c n) in
structure v157942 : Prop where
  ok : ∀ x ∈ D.X, ∀ ζ : ℂ, 0 ≤ ζ.im → v364617 x (ζ • n)
  w443008 : ∀ x ∈ D.X, ∀ m : ℤ, val ψ k x (((P * m : ℝ) : ℂ) • n) = ψ x
  w382937 : ∀ x ∈ D.X, ∀ S, (∀ s : ℝ, ‖val ψ k x ((s : ℂ) • n)‖ ≤ S) → ∀ t : ℝ, 0 ≤ t → ‖val ψ k x ((I * t) • n)‖ ≤ Real.exp (c * t) * S
theorem v157942.mono (d : v157942 ψ k n P c) {c' : ℝ} (l : c ≤ c') : v157942 ψ k n P c' := ⟨d.ok, d.w443008, fun x hx S h t t0 =>
  (d.w382937 x hx S h t t0).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right l t0))
    ((norm_nonneg _).trans (h 0)))⟩
theorem v858917 (t : ℝ) : (I * t).im = t := by rw [I_mul_im, ofReal_re]
variable (cn : w731612)
include cn
theorem w692588 (h : Ab 𝒲) (hx : x ∈ D.X) (m : Z ∈ 𝒲) (m' : Z' ∈ 𝒲) (o : v364617 x Z) (o' : v364617 (w007744 x (D.e2 Z)) Z') :
    v364617 x (Z' + Z) ∧ val ψ k x (Z' + Z) = val ψ k (w007744 x (D.e2 Z)) Z' / D.w825404 (D.e2 Z) x ^ k := by
  have t := (w354353 w337615 hx (h.v905798 m) (v554185 o) (h.v905798 m')).1 (v554185 o')
  exact ⟨⟨_, by rw [h.add m' m]; exact t⟩, by rw [val, val, h.add m' m, w911380 w337615 hx (w165106 (h.v905798 m') (h.v905798 m)) t,
    ((cn D).1 _ (h.v905798 m) x hx _ (v554185 o)).2.1, mul_pow, div_div]⟩
theorem w358394 {γ : w473129 D.n} (g : w323984 D.L D.y₀ γ) (l : ∀ y ∈ D.X, ψ (v089970 γ y) = D.w825404 (v930430 D γ) y ^ k * ψ y) (hx : x ∈ D.X)
    (w627666 : v298013 D (D.e2 Z)) (o : v364617 x Z) : v364617 (v089970 γ x) (v930430 D γ *ᵥ Z) ∧
      val ψ k (v089970 γ x) (v930430 D γ *ᵥ Z) = val ψ k x Z * D.w825404 (v930430 D γ) x ^ k := by
  have w109143 := w337615
  have a := w611667 g
  have e0 := w505297 a.1 (mul_nonsing_inv _ a.1.1) Z
  have aG : v298013 D (D.e2 (v930430 D γ *ᵥ Z)) := by rw [e0]; exact w165106 a.1 (w165106 w627666 (v449048 a.1 (mul_nonsing_inv _ a.1.1)))
  have e1 : D.e2 (v930430 D γ *ᵥ Z) * v930430 D γ = v930430 D γ * D.e2 Z := by rw [e0, mul_assoc, mul_assoc, nonsing_inv_mul _ a.1.1, mul_one]
  have t := v554185 o
  have s := a.2.2 x hx
  have t2 := (w354353 w109143 hx a.1 s aG).2 (by rw [e1]; exact (w354353 w109143 hx w627666 t a.1).1 (a.2.2 _ t.1) :
    w165337 D _ x (v089970 γ (w007744 x (D.e2 Z))))
  have w367541 := (cn D).1 _ w627666 x hx _ t
  have e := congrArg (· ^ k) ((((cn D).1 _ a.1 x hx _ s).2.1 _).symm.trans ((congrArg (D.w825404 · x) e1).trans (w367541.2.1 _)))
  simp only [mul_pow] at e
  refine ⟨⟨_, t2⟩, ?_⟩
  rw [val, val, w911380 w109143 s.1 aG t2, l _ t.1, div_mul_eq_mul_div, div_eq_div_iff (pow_ne_zero _ ((cn D).1 _ aG _ s.1 _ t2).1)
    (pow_ne_zero _ w367541.1)]
  linear_combination (-ψ (w007744 x (D.e2 Z))) * e
theorem v157942.conj (d : v157942 ψ k n P c) (h : Ab 𝒲) (m : n ∈ 𝒲) {γ : w473129 D.n} (g : w323984 D.L D.y₀ γ)
    (l : ∀ y ∈ D.X, ψ (v089970 γ y) = D.w825404 (v930430 D γ) y ^ k * ψ y) : v157942 ψ k (v930430 D γ *ᵥ n) P c := by
  have q := fun x hx (ζ : ℂ) z => w358394 cn g l hx (h.v905798 (𝒲.smul_mem ζ m)) (d.ok x hx ζ z)
  simp only [mulVec_smul] at q
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩ <;> obtain ⟨x, hx, rfl⟩ := g.2.ge hy
  · exact fun ζ z => (q x hx ζ z).1
  · exact fun m => by rw [(q x hx _ (ofReal_im _).ge).2, d.w443008 x hx, l x hx, mul_comm]
  intro S b t t0
  have j := norm_pos_iff.2 (pow_ne_zero k ((cn D).1 _ (w611667 g).1 x hx _ ((w611667 g).2.2 x hx)).1)
  rw [(q x hx _ (t0.trans_eq (v858917 t).symm)).2, norm_mul, ← le_div_iff₀ j, mul_div_assoc]
  exact d.w382937 x hx _ (fun s => (le_div_iff₀ j).2 (by rw [← norm_mul, ← (q x hx _ (ofReal_im _).ge).2]; exact b s)) t t0
theorem w370023 (hψ : D.w750543 ψ) (c : w122178 D) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {F : E → w295602 D.n ℂ}
    {p : E} (w464246 : AnalyticAt ℂ F p) (ga : ∀ q, v298013 D (D.e2 (F q))) {v : Fin c.N → ℂ} (w573381 : v ∈ c.Ω) (o : v364617 (c.pt v) (F p)) :
    AnalyticAt ℂ (fun q : E × (Fin c.N → ℂ) => val ψ k (c.pt q.2) (F q.1)) (p, v) := by
  have w109143 := w337615
  have w156992 : ∀ u, v298013 D (D.e2 (c.B *ᵥ u)) := fun u => (w109143 D).1 _ (((w109143 D).2.2 _ w350410).2.1 _ (by rw [mulVec_mulVec, c.op.2.2.2.2]))
  have w265582 : ∀ q : E × (Fin c.N → ℂ), q.2 ∈ c.Ω → ∀ y, w165337 D (D.e2 (F q.1)) (c.pt q.2) y ↔
      w165337 D (D.e2 (F q.1) * D.e2 (c.B *ᵥ q.2)) D.y₀ y := fun q hu y => by
    have tr := (((w172982 D).1 _ w350410).2 _ (c.bij.1 _ hu).1).2.1
    rw [v783488.w309628.w929001 c hu] at tr
    exact w354353 w109143 w350410 (w156992 _) tr (ga _)
  have aG : w508730 (w356276 (p, v)) fun q : E × (Fin c.N → ℂ) => D.e2 (F q.1) * D.e2 (c.B *ᵥ q.2) :=
    (w863079.e2 (w402188.2 (AnalyticAt.comp (f := Prod.fst) (x := (p, v)) w464246 analyticAt_fst))).mul
      (w863079.e2 (w402188.2 (AnalyticAt.comp (f := Prod.snd) (x := (p, v)) (v783488.w690583.v957874 c.B.mulVecLin v) analyticAt_snd)))
  have t := (w265582 (p, v) w573381 _).1 (v554185 o)
  obtain ⟨m1, -, w066881⟩ := w754151 w109143 w557745 w350410 aG (fun q => w165106 (ga _) (w156992 _)) t
  refine ((w766587 hψ (m1.mono fun q h => h.1) w066881).div (AnalyticAt.pow (w697322 aG D.y₀) k)
    (pow_ne_zero _ ((cn D).1 _ (w165106 (ga _) (w156992 _)) _ w350410 _ t).1)).congr ?_
  filter_upwards [m1, (continuous_snd.tendsto (p, v)).eventually (c.op.1.eventually_mem w573381)] with q a b
  rw [val, w911380 w109143 (c.bij.1 _ b).1 (ga _) ((w265582 q b _).2 a), w917342 _ (c.pt q.2), v783488.w309628.w929001 c b]
  rfl

end w581521.w926680.w682902
