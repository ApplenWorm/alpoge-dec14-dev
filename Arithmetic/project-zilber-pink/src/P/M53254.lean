import P.M38193
import P.M88368

set_option autoImplicit false
noncomputable section
namespace w581521.w464112
open Matrix w581521.w397618 w581521.w397618.w534253 w581521.v169275 w581521.w243304
open w933418 (v921748 w940399 Eqv w524132 w277309)

def w886032 {p : ℕ} (v : v921748 p) (K : IntermediateField ℚ ℂ) : Prop := ∀ a ∈ K, a ∈ v.V → v.V.valuation (a ^ p - a) < 1
structure w620892 {T : w534253} {D : w063846} (o : w057085 T D) (m : T.w558391) (V : ValuationSubring ℂ) (p : ℕ) (δ : T.G) (x : T.X) : Prop where
  w113447 : w161820 m V p
  w368920 : ∀ (M : ℕ) A, M.Coprime p → A ≤ m.Γ → (∀ g, ∀ γ ∈ D.w499190 M, o.mat g = w277309 γ.1 → g ∈ A) → m.w862183 V A
  iso : ∀ (d : ℕ) g, d.Coprime p → w940399 D D d (o.mat g) → m.v463352 V m g
  w236842 : ∀ (g : T.G) y, m.w300491 V y → ∃ s : ℂˣ, m.w300491 V (s • g • y)
  w059037 : ∃ s Φ I τ, w931005 m V p s δ Φ x I τ
  w807418 : ∃ Δ : Subgroup T.G, (∀ g ∈ Δ, ∃ d : ℕ, d.Coprime p ∧ w940399 D D d (o.mat g) ∧ Eqv d 3 (o.mat g) 1) ∧ w962158 m V Δ x
def w817750 (S : w911996) (P : ∀ (D : w063846) (_ : w508236 D.n) (T : w534253), w057085 T D → T.w558391 → T.X → Prop) : Prop :=
  ∀ D 𝔱 T o m x, w524132 D (w057085.pr o x) 𝔱 → Is o 1 (S.C D) 3 m → m.v542217 w340002 x → P D 𝔱 T o m x
def w053719 (S : w911996) : Prop := w817750 S fun D 𝔱 _ o m x => ∀ m₀ : ℕ, 0 < m₀ → ∃ (r N : ℕ) (K : IntermediateField ℚ ℂ), r.Prime ∧
  ¬ r ∣ 3 * m₀ ∧ 0 < N ∧ FiniteDimensional ℚ K ∧ ∀ p, p.Prime → ¬ p ∣ N → ∀ v : v921748 p, (∀ M ∈ w933418.w015331 D.n p, w933418.w581013 v (S.C D) M 0) ∧
    (w886032 v K → ∃ δ, w933418.w396890 v (S.C D) r (3 * m₀) (o.pr x) 𝔱 (o.mat δ) ∧ w620892 o m v.V p δ x)
def w316313 (S : w911996) : Prop := w817750 S fun D 𝔱 _ o m x => ∀ (N : ℕ) (K₁ : IntermediateField ℚ ℂ), 0 < N → FiniteDimensional ℚ K₁ →
  ∃ (s : w933418.v088177) (l : ℕ) (H : w692049.w555103 s.N l) (μ : Fin l → ℤ) (N₀ : ℕ) (K : IntermediateField ℚ ℂ)
    (𝒢 : Set (w933418.w132440 (S.C D) s K N₀)), s.L = H.L ∧ w476069.Std H ∧ (∀ i, H.wt i ⬝ᵥ μ + 1 = (s.w i : ℕ)) ∧ 0 < N₀ ∧ N ∣ N₀ ∧ K₁ ≤ K ∧
    w933418.w176095 (S.C D) s 𝒢 ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₀ → ∀ v : v921748 p, w886032 v K → ∀ r m₀ δ,
      w933418.w396890 v (S.C D) r (3 * m₀) (o.pr x) 𝔱 (o.mat δ) → w620892 o m v.V p δ x → IsAdicComplete (Ideal.span {(p : v.V)}) v.V →
        ∃ 𝒜 Φ, w933418.w840879 v (S.C D) s H 𝒜 Φ 𝒢 (o.pr x) (o.mat δ)
def w653736 (S : w911996) : Prop := ∀ D c 𝔱 T (o : w057085 T D) m, w524132 D c 𝔱 → Is o 1 (S.C D) 3 m → ∃ x, o.pr x = c ∧ m.v542217 w340002 x

theorem w150567 (D : w063846) : w940399 D D 1 1 := by
  have h : D.Hom D 1 := ⟨by simp, fun y hy => by simpa using hy⟩
  exact ⟨one_pos, h, 1, h, one_mul _, one_mul _, fun i j => by
    simp only [one_apply]; split_ifs <;> simp⟩

theorem w572297 (S : w911996) (w622782 : w930257) (rat : w653736 S) (sp : w053719 S) (cr : w316313 S) : w933418.w056319 S := fun D c 𝔱 b m₀ h₀ => by
  obtain ⟨T, o, h⟩ := w622782 D 1 (fun _ => D) (fun _ => S.C D) (fun _ => 1) (fun _ => 3) one_pos
    fun _ => ⟨⟨1, w150567 D⟩, three_pos, dvd_rfl⟩
  obtain ⟨m, hm⟩ := h 0
  obtain ⟨x, rfl, hx⟩ := rat D c 𝔱 T o m b hm
  obtain ⟨r, N, K₁, r1, r2, n0, fd, h1⟩ := sp D 𝔱 T o m x b hm hx m₀ h₀
  obtain ⟨s, l, H, μ, N₀, K, 𝒢, a1, a2, a3, w560602, w531508, w142267, a7, h2⟩ := cr D 𝔱 T o m x b hm hx (3 * m₀ * r * N) K₁
    (by have := r1.pos; positivity) fd
  refine ⟨s, l, H, μ, r, N₀, K, 𝒢, a1, a2, a3, r1, r2, w560602, (dvd_mul_right _ N).trans w531508, a7, fun p hp n v => ?_⟩
  have h1 := h1 p hp.out (fun e => n ((e.mul_left _).trans w531508)) v
  refine ⟨h1.1, fun k => ?_⟩
  obtain ⟨δ, s2, w731930⟩ := h1.2 fun a ha => k a (w142267 ha)
  exact ⟨_, s2, h2 p n v k r m₀ δ s2 w731930⟩

end w581521.w464112
