import P.M74162
import P.M74014
import P.M46280
import P.M69575

set_option autoImplicit false
noncomputable section
namespace w872523.P.w704041
open Matrix w595962

theorem w404077 {K : w807688.w870640} {A : w807688.w589644 K} {e : w807688.w340002 →+* ℂ} {g : ℕ} (F : w683817 A e g) :
    ∃ E, w223412 F.complex E 0 := by
  have d := F.dim_eq
  subst d
  have x : v790910.w236420 (X := w357067.w664428.w321856 A) F.parameter F.exp := ⟨F.w930496.1, F.w930496.2, F.w930496.3, F.w930496.4⟩
  obtain ⟨H, h1, h2⟩ := w239205.T.w199792 (B := w357067.w664428.w321856 A) x (v790910.w413205 K (w357067.w664428.w321856 A) _ _ _ _ x)
  have m : ∀ a, F.exp (F.period *ᵥ Pi.single a 1) = 0 := fun a => (F.kernel _).2 ⟨Pi.single a 1,
    congrArg _ (funext fun i => by simp [Pi.single_apply])⟩
  obtain ⟨E, a, p⟩ := v489398 h1 F.w154870.1 F.w154870.2.1 fun a b => h2 _ (m a) _ (m b)
  exact ⟨E, a, p, 0, by simp⟩

theorem v509008 {K : w807688.w870640} {χ : w807688.v419327 K →* w200342} (h : w063272 χ) (s : w807688.v419327 K) : χ s ∈ w603599 := by
  simp only [w603599, Subring.mem_iInf]
  exact fun N N' d => w555095 s.1 (χ s) (h s) N N' d

theorem v308409 {K : w807688.w870640} [NumberField K] {A : w807688.w589644 K} {e : w807688.w340002 →+* ℂ} {g : ℕ}
    (F : w683817 A e g) {χ : w807688.v419327 K →* w200342} (h : w063272 χ) :
    ∃ E, v209832 F.complex E ∧ ∀ s, w403993 (F.law s) (χ s) E E := by
  obtain ⟨E, hE⟩ := w404077 F
  obtain ⟨c1, c2⟩ := w800117 K A e g F χ h E 0 hE
  let v : w200342 →+* ZMod (16 : ℕ+) := Pi.evalRingHom (fun N : ℕ+ => ZMod N) 16
  refine v588094 F.law χ ((v.mapMatrix.toMonoidHom.comp F.law).prod (v.toMonoidHom.comp χ)) E (v209832 F.complex)
    (fun a b p q => ⟨by rw [transpose_add, p.1, q.1, neg_add], ?_⟩)
    (fun s => (c1 s).imp fun D k => ⟨⟨k.1, k.2.1⟩, k.2.2⟩) fun s o => c2 s (congrArg Prod.fst o) (congrArg Prod.snd o)
  have := p.2.add q.2
  rw [← Matrix.mul_add] at this
  exact (congrArg (fun X => (F.complexᵀ * X).PosDef) (w170420 (R := ℝ) a b)).mpr this

end w872523.P.w704041

open w872523.P.w704041 Matrix in
theorem w872523.P.w455305 (_ : w872523.w023956) : w872523.w316072 := by
  intro K _
  obtain ⟨χ, h⟩ := w595962.w993061 K
  refine ⟨fun s => ⟨χ (w872523.w670872 s), v509008 h _⟩, fun A e g Φ ⟨F, hj, hl, _⟩ => ?_⟩
  obtain ⟨E, r, c⟩ := v308409 F h
  refine ⟨E, by rw [hj]; exact v728589 F.w154870.1 F.w154870.2.1, by rw [hj]; exact r, fun s => ?_⟩
  have k : (F.law (w872523.w670872 s))ᵀ * E.map (↑) * F.law (w872523.w670872 s) = χ (w872523.w670872 s) • E.map (↑) := c (w872523.w670872 s)
  rw [← hl] at k
  have z : (w872523.v930430 w872523.w603599 E).map w872523.w603599.subtype = E.map (↑) := Matrix.ext fun i l => map_intCast w872523.w603599.subtype (E i l)
  apply Matrix.map_injective (f := w872523.w603599.subtype) Subtype.val_injective
  beta_reduce
  rw [Matrix.map_mul, Matrix.map_mul, z]
  refine k.trans ?_
  rw [← z]
  rfl
