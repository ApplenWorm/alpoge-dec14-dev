module
public import P.M69161
public import P.M47615
public import P.M50673

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace w883580.Field
open w357961

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

structure w018710 (P : Nat.Primes) (𝔓 : Ideal (𝓞 L)) where
  ε : ℕ → 𝓞 L
  hε : w265047 P ε
  w316566 : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N
  hε0 : ∀ (N : ℕ) (w946848 : Ideal (𝓞 L)), w946848.IsPrime → ((P : ℕ) : 𝓞 L) ∈ w946848 → w946848 ≠ 𝔓 → ε N ∈ w946848 ^ N
  u : ∀ (κ : Type) [Fintype κ], (h.A.pl P).T.Sub (κ × h.D)
  u' : ∀ (κ : Type) [Fintype κ], (h.A.pl P).T.Sub (κ × h.D)
  hu : w581611 (h.A.pl P).T h.ω ε u
  hu' : w581611 (h.A.pl P).T h.ω (fun N => 1 - ε N) u'
  hcard : Nat.card (𝓞 L ⧸ 𝔓) = (P : ℕ) ^ w008867 L P 𝔓
  w963359 : w005550 (h.A.pl P).T h.ω P 𝔓 u (w008867 L P 𝔓)
  a : w963359.T'.w696799 (w354531 v642603)
  ha : ∀ (g : w354531 v642603) {κ : Type} [Fintype κ], ∀ S ∈ w963359.T'.C κ,
    w963359.J κ (a.app g S) = (h.A.w167406 P).app g (w963359.J κ S)

theorem w490763 {O : Type} [CommRing O] {P : ℕ} {ε : ℕ → O} (hε : w265047 P ε) :
    w265047 P (fun N => 1 - ε N) := by
  intro N
  refine ⟨?_, ?_⟩
  · have h1 : (1 - ε N) * (1 - ε N) - (1 - ε N) = ε N * ε N - ε N := by ring
    rw [h1]
    exact (hε N).1
  · have h2 : (1 - ε (N + 1)) - (1 - ε N) = -(ε (N + 1) - ε N) := by ring
    rw [h2]
    exact neg_mem (hε N).2

theorem w018710.v221347 {P : Nat.Primes} (hP : w767388 L P) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime]
    (w999793 : ((P : ℕ) : 𝓞 L) ∈ 𝔓) : Nonempty (h.w018710 P 𝔓) := by
  obtain ⟨ε, hε, w316566, hε0⟩ := w077259 hP 𝔓 w999793
  obtain ⟨val, w107972, w940719⟩ := w491206 hP 𝔓 w999793
  obtain ⟨hf, hcard⟩ := w452650 (L := L) 𝔓 w999793
  obtain ⟨u, hu⟩ := w090957 (h.A.pl P).T h.ω (h.A.w391798 P) hε
  obtain ⟨u', hu'⟩ := w090957 (h.A.pl P).T h.ω (h.A.w391798 P) (w490763 hε)
  obtain ⟨w963359, -⟩ := w943309 (h.A.pl P).T h.ω (h.A.w391798 P) hε 𝔓 val w107972 w940719 w316566 hε0 hu
    (w008867 L P 𝔓) hf hcard (fun p hp => w357961.w257410.w660854 h.A P hp)
  obtain ⟨a, ha⟩ := w622711 (h.A.w391798 P) hε hu w963359 (h.A.w167406 P)
  exact ⟨⟨ε, hε, w316566, hε0, u, u', hu, hu', hcard, w963359, a, ha⟩⟩

end Ext

end w883580.Field
