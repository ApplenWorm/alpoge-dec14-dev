import P.M96345
import P.M23159
import P.M53254

set_option autoImplicit false
noncomputable section
namespace w581521.w464112
open Matrix w581521.w397618 w581521.w933418 w581521.w243304

def w900565 {D : w063846} (C : D.v410370) {T : w534253} (o : w057085 T D) (m : T.w558391) (ε : m.κ ≃ Fin (C.r 3)) : Prop :=
  v568754.w654877 D 3 (C.θ 3) T.k ∧ ∃ a : ℂ, ∀ y ∈ D.X, ∀ i, T.ev (o.sec y) (m.z i) = a * C.θ 3 y (ε i)
def w703714 (s : v088177) {l : ℕ} (H : w692049.w555103 s.N l) (μ : Fin l → ℤ) : Prop := s.L = H.L ∧ w476069.Std H ∧ ∀ i, H.wt i ⬝ᵥ μ + 1 = (s.w i : ℕ)
structure w319430 {D : w063846} (C : D.v410370) (𝔱 : w508236 D.n) {T : w534253} (o : w057085 T D) (m : T.w558391) (x : T.X) {p : ℕ} (v : v921748 p) (K : w559729) (r m₀ : ℕ)
    (δ : T.G) : Prop where
  one : w886032 v K
  w729349 : w153377 v
  w073250 : r.Coprime p ∧ m₀.Coprime p
  w883369 : w396890 v C r (3 * m₀) (o.pr x) 𝔱 (o.mat δ)
  w072863 : w620892 o m v.V p δ x
  w145165 : w572068.w348785 v C o m δ
def w328428 (S : w911996) : Prop := w817750 S fun D 𝔱 _ o m x => ∀ ε, w900565 (S.C D) o m ε → ∀ (N : ℕ) (K₁ : w559729), 0 < N → FiniteDimensional ℚ K₁ →
  ∃ (s : v088177) (l : ℕ) (H : w692049.w555103 s.N l) (μ : Fin l → ℤ) (N₀ : ℕ) (K : w559729) (𝒢 : Set (w132440 (S.C D) s K N₀)), w703714 s H μ ∧ 0 < N₀ ∧
    N ∣ N₀ ∧ K₁ ≤ K ∧ w176095 (S.C D) s 𝒢 ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₀ → ∀ (v : v921748 p) r m₀ δ, w319430 (S.C D) 𝔱 o m x v K r m₀ δ →
      ∃ 𝒜, w889322 v (S.C D) s H 𝒜 𝒢 r (3 * m₀) (o.pr x) 𝔱 o m ε.symm
def w364640 (S : w911996) : Prop := w817750 S fun D 𝔱 _ o m x => ∀ ε, w900565 (S.C D) o m ε → ∀ (s : v088177) l (H : w692049.w555103 s.N l) μ N₀ K
  (𝒢 : Set (w132440 (S.C D) s K N₀)), w703714 s H μ → 0 < N₀ → w176095 (S.C D) s 𝒢 → ∃ N₁ : ℕ, 0 < N₁ ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₁ →
    ∀ (v : v921748 p) r m₀ δ, w319430 (S.C D) 𝔱 o m x v K r m₀ δ → ∀ 𝒜, w889322 v (S.C D) s H 𝒜 𝒢 r (3 * m₀) (o.pr x) 𝔱 o m ε.symm →
      ∃ Φ, w702175 v (S.C D) s H 𝒜 Φ (o.pr x) (o.mat δ)

theorem w511296 (S : w911996) (all : w588762 S) (w622782 : v132643.w415626) (rat : w653736 S) (sp : w053719 S) (w145165 : w572068.w824036) (w002935 : w328428 S) (phi : w364640 S) :
    w235818 S := fun D c 𝔱 b m₀ h₀ => by
  obtain ⟨T, o, m, hm, wt, ε, a, ha⟩ := w622782 D (S.C D) 3 three_pos dvd_rfl
  obtain ⟨x, rfl, hx⟩ := rat D c 𝔱 T o m b hm
  obtain ⟨r, N, K₁, r1, r2, n0, fd, h1⟩ := sp D 𝔱 T o m x b hm hx m₀ h₀
  obtain ⟨K₂, w240803, N₂, w570428, h3⟩ := w145165 S all D _ 𝔱 3 T o m b three_pos dvd_rfl hm rfl
  obtain ⟨s, l, H, μ, N₀, K, 𝒢, sh, w560602, w531508, w142267, a7, h2⟩ := w002935 D 𝔱 T o m x b hm hx ε ⟨wt, a, ha⟩ (3 * m₀ * r) (K₁ ⊔ K₂)
    (by have := r1.pos; positivity) inferInstance
  obtain ⟨N₁, n1, h4⟩ := phi D 𝔱 T o m x b hm hx ε ⟨wt, a, ha⟩ s l H μ N₀ K 𝒢 sh w560602 a7
  refine ⟨s, l, H, μ, r, N₀, K, 𝒢, sh.1, sh.2.1, sh.2.2, r1, r2, w560602, w531508, a7, N * N₂ * (N₀ * N₁), by positivity, fun p hp n v => ?_⟩
  simp only [hp.out.dvd_mul, not_or] at n
  have h1 := h1 p hp.out n.1.1 v
  refine ⟨h1.1, fun k => ?_⟩
  obtain ⟨δ, s2, w731930⟩ := h1.2 fun a ha => k a (w142267 (le_sup_left (a := K₁) ha))
  refine ⟨_, s2, fun w729349 => ?_⟩
  obtain ⟨j, A, e⟩ := s2.w698839.2.2.1
  have g : w319430 (S.C D) 𝔱 o m x v K r m₀ δ := ⟨k, w729349, ⟨(hp.out.coprime_iff_not_dvd.mpr fun d => n.2.1 ((d.mul_left _).trans w531508)).symm,
    (hp.out.coprime_iff_not_dvd.mpr fun d => n.2.1 (((d.mul_left 3).mul_right _).trans w531508)).symm⟩, s2, w731930,
    h3 p hp.out n.1.2 v.V v.lt v.lt (fun a ha => k a (w142267 (le_sup_right (a := K₁) ha))) δ ⟨s2.w698839.1, s2.w698839.2.1,
      ⟨j, of fun i i' => m₀ * A i i', e.trans (by ext; simp [mul_assoc])⟩, s2.w698839.2.2.2⟩⟩
  obtain ⟨𝒜, F⟩ := h2 p n.2.1 v r m₀ δ g
  obtain ⟨Φ, G⟩ := h4 p n.2.2 v r m₀ δ g 𝒜 F
  exact ⟨𝒜, Φ, w260626 F G⟩

end w581521.w464112
