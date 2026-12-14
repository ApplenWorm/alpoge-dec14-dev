import P.M99344
import P.M92253

set_option autoImplicit false
noncomputable section
namespace w581521.w933418
open Matrix w581521.w397618

variable {p : ℕ} [Fact p.Prime] {v : v921748 p} {D : w063846} {C : D.v410370} {s : v088177} {M : ℕ} (a : w289150 v C s M) (b : w289150 v C s 3)
  {B : Type} [CommRing B] (ι : a.R →+* B) (w662836 : (B →+* v.V) → w295602 D.n ℝ → w427199 D.n ℚ → Prop) (g : Fin (C.r 3) → B)
def w131891 (f : Fin (C.r 3) → a.R) (r : a.R) : Prop := ∀ (F : Type) [Field F] [CharZero F] (z : a.R →+* F),
  IsAlgebraic (Subring.closure (z '' (Set.range f ∪ {c | ∀ i, a.d i c = 0}))) (z r)
def w803681 (i : Fin (C.r 3)) (f : Fin (C.r 3) → b.R) : Prop := ∃ (e n : ℕ) (u : Fin n → B) (w : Fin n → w427199 s.N b.R),
  ((∀ k r r', w131891 b f (w k r r')) ∧ ∀ j, w131891 b f (b.t j)) ∧
  (∀ x' ψ y β E E', w662836 x' y β → a.w662836 (x'.comp ι) y E → b.w662836 ψ (v159054 β y) E' →
    ((p : ℂ) ^ e) • (E' * v083616 β) = (∑ k, x' (u k) • (w k).map ψ).map (fun z => (z : ℂ)) * E) ∧
  ∀ (A : Type) [CommRing A] (x' : B →+* A) (ψ : b.R →+* A), IsRegular (p : A) → IsHausdorff (Ideal.span {(p : A)}) A →
    (∀ l, x' (g l) = x' (g i) * ψ (f l)) → ∀ c, c = ∑ k, x' (u k) • (w k).map ψ → w925180 c ∧ w661946 s ((p : A) ^ e) c ∧
      ∀ d : Derivation ℤ A A, c.map d + c * ad s.L A (∑ j, d (x' (ι (a.t j))) • fun r => x' (ι (a.A j r))) =
        ad s.L A (∑ j, d (ψ (b.t j)) • fun r => ψ (b.A j r)) * c
def w296146 {T : w534253} (o : w057085 T D) (m : T.w558391) (e : Fin (C.r 3) → m.κ) (f : Fin (C.r 3) → a.R) : Prop :=
  ∀ x' y β I τ (ϑ : B →+* v169275.v071449 T ℂ), w662836 x' (o.pr y) (o.mat β) → v169275.w082618 m v.V y I τ →
    (∀ r, MvPowerSeries.constantCoeff (ϑ r) = x' r) → (∀ j l, ϑ (ι (f j)) * τ (m.z (e l)) = ϑ (ι (f l)) * τ (m.z (e j))) →
    ∀ j l, ϑ (g j) * τ (T.ρ β⁻¹ (m.z (e l))) = ϑ (g l) * τ (T.ρ β⁻¹ (m.z (e j)))
variable (v C s) {l : ℕ} (H : w692049.w555103 s.N l) (𝒜 : ∀ M, Set (w289150 v C s M))
structure w889322 {K : IntermediateField ℚ ℂ} {N : ℕ} (𝒢 : Set (w132440 C s K N)) (r m₀ : ℕ) (c : w295602 D.n ℝ) (𝔱 : w508236 D.n) {T : w534253} (o : w057085 T D)
    (m : T.w558391) (e₀ : Fin (C.r 3) → m.κ) : Prop extends w023148 v C s H 𝒜 𝒢 r m₀ c 𝔱 where
  w800795 : ∃ k : ℕ, ∀ M j 𝓗, Stab v C j 𝓗 → ∀ a ∈ 𝒜 M, ∀ i f, v209447 a i f → ∃ (B : Type) (_ : CommRing B) (ι : a.R →+* B),
    ∃ w662836 e g, w129986 a ι w662836 g k e i 𝓗 ∧ w296146 a ι w662836 g o m e₀ f ∧ ∀ b ∈ 𝒜 3, ∀ i' f', v209447 b i' f' → w803681 a b ι w662836 g i' f'
  w373349 : ∀ a ∈ 𝒜 3, ∀ i f, v209447 a i f → ∀ (k : ℕ) (h : MvPolynomial (Fin (C.r 3)) ℤ), h.IsHomogeneous k →
    (∃ y, w265173 v C (h.map (Int.castRingHom _)) y) → ¬ (p : a.R) ∣ MvPolynomial.aeval f h
  exp : ∀ a ∈ 𝒜 3, ∀ i f, v209447 a i f → ∀ x y E I τ, a.w662836 x (o.pr y) E → v169275.w082618 m v.V y I τ → ∃ Θ : a.R →+* v169275.v071449 T ℂ,
    (∀ r, v169275.w387077 v.V (Θ r) ∧ MvPowerSeries.constantCoeff (Θ r) = x r) ∧ ∀ j l, Θ (f j) * τ (m.z (e₀ l)) = Θ (f l) * τ (m.z (e₀ j))
variable {v C s H 𝒜} {Φ : ∀ {M} (a : w289150 v C s M), (a.R →+* a.R) → w427199 s.N a.R}
theorem w260626 {K : IntermediateField ℚ ℂ} {N : ℕ} {𝒢 : Set (w132440 C s K N)} {T : w534253} {o : w057085 T D} {m : T.w558391} {r m₀ e₀ c 𝔱 δ}
    (F : w889322 v C s H 𝒜 𝒢 r m₀ c 𝔱 o m e₀) (G : w702175 v C s H 𝒜 Φ c δ) : w241921 v C s H 𝒜 Φ 𝒢 r m₀ c 𝔱 δ :=
  { F.tow023148, G with
    phi := fun M a h => ⟨(F.dom M a h).1, (F.dom M a h).2, G.w139163 M a h⟩
    sig := fun σ σ' M y y' u h1 h2 h3 a ha => by
      obtain ⟨b, hb, ι, ⟨c, hc, j, s1, s2⟩, h⟩ := F.w620617 σ σ' M y y' u h1 h2 h3 a ha
      exact ⟨b, hb, ι, fun i => ⟨(congrArg ι (s1.1 i).1).symm.trans (s2.1 i).1,
        fun r => (congrArg ι ((s1.1 i).2 r)).symm.trans ((s2.1 i).2 r)⟩, G.iso M a ha b hb c hc ι j s1 s2, h⟩
    w454890 := F.w800795.imp fun _ h M j 𝓗 h1 a ha i f h2 => by
      obtain ⟨B, r, ι, w662836, e, g, h, -, h'⟩ := h M j 𝓗 h1 a ha i f h2
      refine ⟨B, r, ι, w662836, e, g, h, fun b hb i' f' h3 => ?_⟩
      obtain ⟨e, n, u, w, -, k⟩ := h' b hb i' f' h3
      exact ⟨e, n, u, w, k⟩ }

end w581521.w933418
