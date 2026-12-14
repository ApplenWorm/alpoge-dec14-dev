module
public import P.M57117
public import P.M05773
public import P.M87623

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace w883580.Field
open w357961

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

structure w005550 (T : v556251) (ω : Module.Basis D ℤ O) (P : Nat.Primes) (𝔓 : Ideal O)
    (u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)) (f : ℕ) where
  T' : v556251
  w874907 : w924590.{0} O
  iso : ∀ (κ : Type) [Fintype κ], w874907.tov747052.Sub κ ≃o T'.Sub κ
  J : ∀ (κ : Type) [Fintype κ], T'.Sub κ ↪o T.Sub (κ × D)
  w471810 : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (S : T.Sub (κ × D)),
    S ∈ Set.range (J κ) ↔ w937777 T ω S
  w549798 : ∀ {κ : Type} [Fintype κ] (A B : T'.Sub κ), T.rel (J κ A) (J κ B) = (f : ℝ≥0∞) * T'.rel A B
  w036267 : ∀ (κ : Type) [Fintype κ], J κ (T'.o.pow κ) = u κ
  w926789 : ∀ {κ : Type} [Fintype κ] (S : T'.Sub κ), S ∈ T'.C κ ↔ J κ S ∈ T.C (κ × D) ∧
    Tendsto (fun φ : ℝ => T.rel (J κ S) (T.w857491 (-φ) (u κ))) atTop (𝓝 0)
  w751805 : ∀ (r : ℝ) {κ : Type} [Fintype κ], ∀ S ∈ T'.C κ, J κ (T'.w857491 r S) = T.w857491 r (J κ S)
  w551462 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (S : T'.Sub κ),
    J κ' (S.map t) = w796711 T ω (tov129527 t) (J κ S)
  w906941 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (S : T'.Sub κ'),
    J κ (S.v663963 t) = w121190 T ω (tov129527 t) (J κ' S)
  w330436 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : T'.Sub κ),
    J κ' (iso κ' (((iso κ).symm S).map t)) = w796711 T ω t (J κ S)
  w300624 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : T'.Sub κ'),
    J κ (iso κ (((iso κ').symm S).v663963 t)) = w121190 T ω t (J κ' S)
  w041358 : ∀ {κ : Type} [Fintype κ] (A B : w874907.tov747052.Sub κ), T'.rel (iso κ A) (iso κ B) = w874907.rel A B
  iso_map : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (A : w874907.tov747052.Sub κ),
    iso κ' (A.map (tov129527 t)) = (iso κ A).map t
  w798789 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ ℤ) (B : w874907.tov747052.Sub κ'),
    iso κ (B.v663963 (tov129527 t)) = (iso κ' B).v663963 t
  w091240 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (A : w874907.tov747052.Sub κ) (B : w874907.tov747052.Sub κ'),
    iso (κ ⊕ κ') (A.w530411 B) = (iso κ A).w530411 (iso κ' B)
  w859572 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T'.C κ,
    iso κ' (((iso κ).symm S).map t) ∈ T'.C κ'
  w875086 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T'.C κ, ∀ S' ∈ T'.C κ',
    S ⊓ iso κ (((iso κ').symm S').v663963 t) ∈ T'.C κ
  w616575 : ∀ (r : ℝ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T'.C κ,
    T'.w857491 r (iso κ' (((iso κ).symm S).map t)) = iso κ' (((iso κ).symm (T'.w857491 r S)).map t)
  w049420 : ∀ (r : ℝ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), ∀ S ∈ T'.C κ,
    ∀ S' ∈ T'.C κ', T'.w857491 r (S ⊓ iso κ (((iso κ').symm S').v663963 t)) =
      T'.w857491 r S ⊓ iso κ (((iso κ').symm (T'.w857491 r S')).v663963 t)
  w878183 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O),
    iso κ' (((iso κ).symm (T'.o.pow κ)).map t) ≤ T'.o.pow κ'
  val : O → ℕ
  w086193 : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a
  w873817 : val ((P : ℕ) : O) = 1
  scalar : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (a : O), a ≠ 0 → ∀ S ∈ T'.C κ,
    iso κ (((iso κ).symm S).map (a • (1 : Matrix κ κ O))) = T'.w857491 (val a : ℝ) S

namespace w005550
variable {T : v556251} {ω : Module.Basis D ℤ O} {P : Nat.Primes} {𝔓 : Ideal O}
  {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} {f : ℕ} (w963359 : w005550 T ω P 𝔓 u f)

open Classical in
def w958161 {κ : Type} [Fintype κ] (S : T.Sub (κ × D)) : w963359.T'.Sub κ :=
  if h : ∃ A, w963359.J κ A = S then h.choose else ⊥

end w005550

theorem w943309 [IsDedekindDomain O] (T : v556251) (ω : Module.Basis D ℤ O) {P : Nat.Primes}
    (hT : T.v001542 P) {ε : ℕ → O} (hε : w265047 P ε) (𝔓 : Ideal O) [𝔓.IsPrime] (val : O → ℕ)
    (w107972 : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) (hP : val ((P : ℕ) : O) = 1)
    (w316566 : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (w946848 : Ideal O), w946848.IsPrime → ((P : ℕ) : O) ∈ w946848 → w946848 ≠ 𝔓 → ε N ∈ w946848 ^ N)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : w581611 T ω ε u) (f : ℕ) (hf : 0 < f)
    (hcard : Nat.card (O ⧸ 𝔓) = (P : ℕ) ^ f)
    (w557112 : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p : Matrix ι ι ℤ), p.det ≠ 0 →
      T.rel (T.o.pow ι) ((T.o.pow ι).map p) = (padicValInt P p.det : ℕ)) :
    ∃ w963359 : w005550 T ω P 𝔓 u f, w963359.val = val := by
  classical
  obtain ⟨w382319⟩ := w541476 T ω f hf
  obtain ⟨B, hB⟩ := w658048 hT hε 𝔓 val w107972 hP w316566 hε0 hu f hf hcard w557112
  subst hB
  exact ⟨{ T' := w194402.w962726 hf w382319 B
           w874907 := w382319.w874907
           iso := w382319.iso
           J := w382319.J
           w471810 := w382319.w471810
           w549798 := w382319.w549798
           w036267 := w194402.w740236
           w926789 := fun _ => Iff.rfl
           w751805 := fun r => fun S hS => w194402.w596045 hS r
           w551462 := w382319.w551462
           w906941 := w382319.w906941
           w330436 := w194402.w441938
           w300624 := w194402.w234784
           w041358 := w382319.w041358
           iso_map := w382319.iso_map
           w798789 := w382319.w798789
           w091240 := w382319.w091240
           w859572 := w194402.w981905
           w875086 := w194402.w479953
           w616575 := fun r => fun t S hS => w194402.w463294 r t hS
           w049420 := fun r => fun t S hS S' hS' => w194402.w953201 r t hS hS'
           w878183 := w194402.w741439
           val := val
           w086193 := w107972
           w873817 := hP
           scalar := fun a ha S hS => (w382319.J _).injective (by
             refine (w194402.w441938 (a • (1 : Matrix _ _ O)) S).trans ?_
             change w711097 T ω a (w382319.J _ S) = w382319.J _ (w194402.w144581 w382319 (val a : ℝ) S)
             rw [w194402.w596045 hS]
             exact w912317 hT hε 𝔓 val w107972 hP w316566 hε0 B hu hS.1 (w382319.w899903 S) hS.2 a ha) }, rfl⟩

theorem w622711 {T : v556251} {ω : Module.Basis D ℤ O} {P : Nat.Primes} (hT : T.v001542 P)
    {ε : ℕ → O} (hε : w265047 P ε) {𝔓 : Ideal O} {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)}
    (hu : w581611 T ω ε u) {f : ℕ} (w963359 : w005550 T ω P 𝔓 u f) {Γ : Type} [Group Γ] (a : T.w696799 Γ) :
    ∃ a' : w963359.T'.w696799 Γ, ∀ (g : Γ) {κ : Type} [Fintype κ], ∀ S ∈ w963359.T'.C κ, w963359.J κ (a'.app g S) = a.app g (w963359.J κ S) :=
  w396696 hT hε hu ⟨w963359.T', w963359.J, w963359.w471810, w963359.w549798, w963359.w036267, w963359.w926789, w963359.w751805, w963359.w551462, w963359.w906941⟩ a

end w883580.Field
