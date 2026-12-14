import P.M42472
import P.M86607
import P.M93128
import P.M23623
import P.M09274
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w556393.w579530
open Matrix w380013 w380013.K w380013.A w380013.w559729 w063846 MvPowerSeries
open Lie (v298013)
open w692049 (w555103)
open w933418 (w940399 v159054 v083616)
open Ideal (mem_span_singleton)
variable {p : ℕ} {A : Type} [CommRing A]
section
variable {n l N : ℕ} {H : w555103 n l} {μ ν : Fin l → ℤ} {Λ : w476069.v574918 l} {g u x : w427199 n A}
end
def w560377 : Prop := w921096 (w185926 := (w399838.Y.v836415 2)) (Sₜ := w399838.Y.w632472.top) fun {p} e _ => (∀ g ∈ w476069.G e.H (w476069.w095070 ⊤ e.μ) (⊤ : Subring e.W), v298013 e.H.L g) ∧
  (∀ g ∈ w619142 e.H e.μ e.w836620, ∃ g' ∈ w619142 e.H e.μ e.w836620, g * g' = 1) ∧ ∀ N, ∀ x ∈ v885827 p e.H e.μ e.w836620 N, w938593 p e.H ⊤ (2 * N) x ∧ w925180 e.H e.μ x
theorem w123828 (w : w460388) (rel : w476069.w537828) : w560377 := fun s => (rel _ _ s.H s.hH.1).v817128 fun c h => ⟨h.1, fun p e u l => by
  subst u
  obtain ⟨a, b, k⟩ := Nat.Coprime.cast (R := e.W) (e.v.hp.1.coprime_factorial_of_lt l)
  obtain ⟨d, o⟩ := (isUnit_of_mul_isUnit_right (w324479 (w788783 w e).2.1.2 isUnit_one ⟨-a, by linear_combination k⟩ :
    IsUnit (b * c.factorial))).exists_left_inv
  have r := (h.2 (w476069.w095070 ⊤ e.μ) e.W ⊤ ⟨d, trivial, o⟩).2.1
  refine ⟨fun g m => (r g m).1, fun g m => (r g m.1).2.2.imp fun g' q => ⟨⟨q.1, (r g m.1).1.1.mul_left_cancel ?_⟩, q.2⟩, ?_⟩
  · rw [q.2, ← m.2, ← Matrix.map_mul, q.2, Matrix.map_one _ (map_zero _) (map_one _)]
  · rintro N _ ⟨ν, g, m, q, rfl⟩
    exact ⟨w262505 (w010616 (w725154 e.tow681938) q) (w275190 (v599770 (r g m.1).1)), w318516 (w885129 _) (w567438 m.1)⟩⟩
variable {D : w063846} {𝒞 : D.v410370} [Fact p.Prime] {e : w579524 D 𝒞 p} {α β : w427199 D.n ℚ} {d k M N : ℕ}
def w328214 : Prop := w786381 (w185926 := (w399838.Y.v836415 22)) (Sₜ := w399838.Y.w632472.top) fun {D _ p _} e _ => ∀ N, w725118 e (4 * N + 1) fun {L _ U _} I => U.w806956 → ∀ n ∈ v885827 p e.H e.μ e.w836620 N,
  ∃ a' ∈ e.𝒜 L, ∃ κ ∈ w784683 D p 3, U.w962158 {z | ∃ x' g, v298013 e.H.L g ∧ w754265 N a' κ (z.comp I.x) x' (g * n * I.e.map z)}
theorem w723107 (w : w460388) (w646542 : w560377) (w022064 : w526299) (w583643 : w197801) (w779923 : w843167) : w328214 := w581521.w380013.w786381.up ( w400162 (w575629 w646542) <| w400162 w022064 <| w400162 w583643 <| w400162 w779923 <|
    w844077 fun D C p _ e _ h3 _ w779923 _ w583643 _ ⟨E₀, w022064⟩ _ w646542 N M c a m U φ I l nb w293545 _ ⟨ν, g₀, m₀, hν, en⟩ => by
  subst en
  obtain ⟨g₁, m₁, i₁⟩ := w646542.2.1 g₀ m₀
  obtain ⟨𝓕, f1, f2, w207706⟩ := e.w369873.fin M c
  obtain ⟨κ, w456038, w475049⟩ := v500975 (p := p) D (3 * M) (2 * N)
  haveI := f2.to_subtype
  haveI : NeZero (3 * M) := ⟨fun z => by
    obtain rfl : M = 0 := by omega
    simp at c; omega⟩
  refine (w546767 w293545 (w583643 _ E₀ w022064 M c a m U φ I l nb g₁ m₁) (fun i : ↥𝓕 × w427199 D.n (ZMod (3 * M)) => {z | ∃ x' g, v298013 e.H.L g ∧
    w754265 N i.1.1 (κ i.2) (z.comp I.x) x' (g * (w225860 p e.H e.μ N ν e.W * g₀) * I.e.map z)}) ?_).elim fun i h => ⟨i.1, f1 i.1.2, _, w456038 i.2, h⟩
  rintro z - ⟨-, β, E, ε, ⟨d, cd, hb⟩, u, w033666, cp⟩
  obtain ⟨⟨F, t, ht, f, rfl⟩, r⟩ := w022064
  obtain ⟨τ, s, hs, ⟨h, w802905, w538570, w179563, w413218⟩, v⟩ := f.ty2 N ν hν
  have k := w138600 (w138600 w538570 (w285142 f.del.1 f.del.2 N).1) (w991288 hb)
  obtain ⟨d', β', w576969, hb', w488808⟩ := (w779923.2.2.1 _ (w803180 k)).2
  rw [w803080 hb', ← w439922] at w488808
  replace hb' := w991288 hb'
  generalize β'⁻¹ = β' at hb' w488808
  have w225275 : β' * (τ * e.δ ^ N * β⁻¹) * β = β' * (τ * e.δ ^ N) := by rw [mul_assoc, mul_assoc, w840396 hb, mul_one]
  have ha : w940399 D D (p ^ (2 * N)) _ := w048594 (w576969.mul_left cd) (by convert w138600 hb' k using 1; ring) w488808
  generalize β' * (τ * e.δ ^ N * β⁻¹) = α at w225275 ha w488808
  obtain ⟨a', m', w005195, E', u'⟩ := w207706 _ (e.w236842 _ _ _ ha (w238020 u))
  obtain ⟨i, hi⟩ := w475049 α ha w488808
  obtain ⟨x, ε₀, -, e2, -, w694113, -⟩ := r M c a m β _ E ⟨d, cd, hb⟩ u
  obtain rfl : ε₀ = ε := Matrix.map_injective (e.w.V.subtype_injective.comp (w671525 e.toLoc)) (w458016 u (show w364621 e ε₀ * E = w364621 e ε * E by
    simpa only [Matrix.mul_assoc, w233892 hb, Matrix.mul_one] using congrArg (fun x : w387038 e => x * v083616 β⁻¹) (w694113.trans w033666.symm)))
  obtain ⟨x', ε', rfl, f2, -, w816711, -⟩ := r M c a' (f1 m') β' w005195 E' ⟨d', w576969, hb'⟩ (w154042 w802905 w225275 ▸ u')
  have b := w939312 (v599770 (w646542.1 _ m₀.1)) (w179757 (v599770 I.fr.1.1) z)
  obtain ⟨g, g2, w731638⟩ := conj (w788783 w _).2.1 (w010616 (w725154 e.tow681938) hν) (w939312 (v599770 e2) (w860305 b)).1 fun i j => by
    rw [← mul_nonsing_inv _ (w433939 b), ← sub_mul, ← one_mul ε₀, ← i₁, mul_assoc, ← mul_sub, mul_assoc]
    exact w442963.w138027 (fun i j => by rw [← neg_sub]; exact neg_mem (cp i j)) _ _ i j
  refine ⟨(⟨a', m'⟩, i), x', _, (w939312 (w860305 (v599770 f2)) (w939312 (v599770 (w646542.1 s (Submonoid.mem_sup_left hs.1))) (v599770 g2))).1, α, _,
    ⟨d * d', β, β', τ, h, cd.mul_left w576969, mul_one β ▸ w138600 hb (w089934 hb'.1), one_mul β' ▸ w138600 (w089934 hb.1) hb', rfl, w802905, w538570, w179563, w413218, w225275⟩,
    ha, hi, E, E', u, u', ?_⟩
  rw [show ε'⁻¹ * (s * g) * (w225860 p e.H e.μ N ν e.W * g₀) * I.e.map z = ε'⁻¹ * (s * w225860 p e.H e.μ N ν e.W * ε₀) by
    rw [← nonsing_inv_mul_cancel_right _ ε₀ (w433939 b), mul_assoc s, ← mul_assoc (w225860 _ _ _ _ _ _), ← w731638]; simp only [mul_assoc]]
  obtain ⟨t, rfl⟩ := w300525 ht
  obtain ⟨s, rfl⟩ := w300525 hs.1
  have cm : diagonal t * w364621 e (diagonal s * w225860 p e.H e.μ N ν e.W) = w364621 e (diagonal s * w225860 p e.H e.μ N ν e.W) * diagonal t := by
    rw [w225860, diagonal_mul_diagonal, show w364621 e (diagonal _) = _ from diagonal_map (map_zero (e.w.V.subtype.comp e.ι))]
    exact commute_diagonal _ _
  have i : w364621 e ε'⁻¹ * w364621 e ε' = 1 := by
    rw [← w014189, nonsing_inv_mul _ (w141970 f2.1)]; exact map_one (e.w.V.subtype.comp e.ι).mapMatrix
  change _ = w364621 e _ * E
  rw [← mul_one α, ← w518282 hb, ← mul_assoc, w225275, ← Matrix.one_mul E', ← i, w728465, w728465, Matrix.mul_assoc _ _ E', Matrix.mul_assoc,
    ← Matrix.mul_assoc (_ * E'), ← Matrix.mul_assoc (_ * E'), w816711, Matrix.mul_assoc _ (w364621 e F), ← Matrix.mul_smul, ← Matrix.smul_mul,
    ← Matrix.mul_smul, v, w014189 _ F, ← Matrix.mul_assoc _ _ (w364621 e F), cm, Matrix.mul_assoc _ _ (w364621 e F), ← w033666, w014189 ε'⁻¹, w014189 _ ε₀]
  simp only [Matrix.mul_assoc, w233892 hb, Matrix.mul_one])
end w581521.w556393.w579530
