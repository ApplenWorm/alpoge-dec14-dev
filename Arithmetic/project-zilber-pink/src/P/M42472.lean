import P.M81000
import P.M22643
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
theorem w165959 (r : IsRegular (p : A)) (h : w938593 p H Λ N x) (e : g * x = u * x) : g = u := h.2.1.elim fun y k =>
  w766342 (r.pow (2 * N)) (by rw [← mul_one g, ← mul_one u, ← mul_smul_comm, ← mul_smul_comm, ← k, ← mul_assoc, e, mul_assoc])
theorem w048808 (r : IsRegular (p : A)) (h : w938593 p H Λ N x) : ∃ y, y * x = (p : A) ^ (2 * N) • 1 := h.2.1.imp fun y k =>
  w766342 (w499337 r h) (by
    rw [← one_mul (y * x), ← smul_mul_assoc, smul_comm x.det, ← adjugate_mul, mul_assoc, ← mul_assoc x, k, smul_mul_assoc, one_mul,
      mul_smul_comm])
theorem w220466 (r : IsRegular (p : A)) (h : w938593 p H Λ N x) (k : w938593 p H Λ N (g * x)) : L.w954675 H.L g := fun v => by
  obtain ⟨y, e⟩ := h.2.1
  have := k.1 (y *ᵥ v)
  rw [mul_assoc, ← mul_smul_comm, h.1, ← mulVec_mulVec _ g, mulVec_mulVec v, e, ← mul_assoc, ← mul_assoc] at this
  refine w766342 (r.pow (2 * N)) ?_
  simpa only [smul_mulVec, one_mulVec, mulVec_smul, L.w758509, mul_smul_comm, smul_mul_assoc] using w165959 r h this
theorem conj (P : w590302 p A) (h : w938593 p H ⊤ (2 * N) x) (a : v298013 H.L u) (c : w686899 p (4 * N + 1) u 1) : ∃ g, v298013 H.L g ∧ g * x = x * u := by
  obtain ⟨y, e⟩ := w048808 P.1 h
  choose v w573381 using fun i j => mem_span_singleton.1 (c i j)
  obtain rfl : u = 1 + (p : A) ^ (4 * N + 1) • of v := eq_add_of_sub_eq' (Matrix.ext w573381)
  have k : (1 + (p : A) • (x * of v * y)) * x = x * (1 + (p : A) ^ (4 * N + 1) • of v) := by
    rw [add_mul, mul_add, smul_mul_assoc, mul_assoc, e, mul_smul_comm, mul_smul_comm, smul_smul, one_mul, mul_one, mul_one, ← pow_succ',
      show 2 * (2 * N) = 4 * N by ring]
  exact ⟨_, ⟨(isUnit_iff_isUnit_det _).2 (w324479 P.2 isUnit_one (by
    rw [det_one_add_smul, add_assoc, add_sub_cancel_left]
    exact dvd_add (dvd_mul_left _ _) ((dvd_pow_self _ two_ne_zero).mul_left _))), w220466 P.1 h (k ▸ w262505 h (w275190 (v599770 a)))⟩, k⟩
theorem w690356 (h : ∀ i, |H.wt i ⬝ᵥ ν| ≤ N) : w938593 p H ⊤ N (diagonal fun i => (p : A) ^ (N - H.wt i ⬝ᵥ ν).toNat) := by
  simp only [abs_le] at h
  refine ⟨fun x => ?_, ⟨diagonal fun i => (p : A) ^ (N + H.wt i ⬝ᵥ ν).toNat, ?_⟩, fun _ _ _ => trivial⟩
  · rw [← smul_mul_assoc, ← diagonal_smul]
    refine w454723 (μ := ν) _ _ _ (fun q i j e => ?_) x
    have := h q; have := h i; have := h j
    rw [Pi.smul_apply, smul_eq_mul, ← pow_add, ← pow_add]; congr 1; omega
  · rw [diagonal_mul_diagonal, smul_one_eq_diagonal]
    congr 1; funext i
    have := h i
    rw [← pow_add]; congr 1; omega
theorem w010616 (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (h : ∀ i, |H.wt i ⬝ᵥ ν| ≤ N) : w938593 p H ⊤ (2 * N) (w225860 p H μ N ν A) :=
  w690356 (N := 2 * N) (ν := ν + (N : ℤ) • μ) fun i => by
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    refine (abs_add_le _ _).trans ?_
    have := mul_le_mul_of_nonneg_left (w i) (Int.natCast_nonneg N)
    rw [abs_mul, Nat.abs_cast]; push_cast; linarith [h i]
theorem w567438 (h : g ∈ w476069.G H (w476069.w095070 ⊤ μ) ⊤) : w925180 H μ g :=
  (sup_le (c := (⟨⟨{g | w925180 H μ g}, w318516⟩, w990750.w906533⟩ : Submonoid (w427199 n A))) (fun _ t => (w300525 t).elim fun d e => e ▸ w885129 d)
    (Submonoid.closure_le.2 (by
      rintro _ ⟨i, -, m, a, -, rfl⟩
      have f : w925180 H μ (ad H.L A (Pi.single i 1)) := w801746.2 (w734571.ad fun j u => by
        obtain rfl : j = i := by_contra fun k => u (Pi.single_eq_of_ne k _)
        exact (show H.wt j ⬝ᵥ μ = 0 from m.2).ge)
      intro j k q
      simp only [w476069.x, Matrix.add_apply, Matrix.smul_apply, sq, f j k q, w318516 f f j k q, w990750.w906533 j k q, smul_zero, add_zero]))) h
end
def w982870 : Prop := w225957 fun {p} e _ => (∀ g ∈ w476069.G e.H (w476069.w095070 ⊤ e.μ) (⊤ : Subring e.W), v298013 e.H.L g) ∧
  (∀ g ∈ w619142 e.H e.μ e.w836620, ∃ g' ∈ w619142 e.H e.μ e.w836620, g * g' = 1) ∧ ∀ N, ∀ x ∈ v885827 p e.H e.μ e.w836620 N, w938593 p e.H ⊤ (2 * N) x ∧ w925180 e.H e.μ x
theorem w634561 (w : w460388) (rel : w476069.w243048) : w982870 := fun s => (rel _ _ s.H s.hH.1).imp fun c h => ⟨h.1, fun p e u l => by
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
theorem w309456 {x : ℚ} (c : d.Coprime p) (h : ((d * k : ℕ) * x).den = 1) (u : ∀ q : w661628 p, ‖(x : ℚ_[q.1.1])‖ ≤ 1) : (k * x).den = 1 := by
  by_contra n
  obtain ⟨q, hq, w269440⟩ := Nat.exists_prime_and_dvd n
  have d0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 fun z => (v387606 (p := p)).ne_one (by simpa [z] using c)
  have := Rat.den_dvd ((d * k : ℕ) * x).num d
  rw [Rat.divInt_eq_div, (Rat.den_eq_one_iff _).1 h, Nat.cast_mul, mul_assoc, Int.cast_natCast, mul_div_cancel_left₀ _ d0] at this
  refine w454609 (p := p) (q := ⟨⟨q, hq⟩, fun z => hq.ne_one (Nat.eq_one_of_dvd_coprimes c ?_ ?_)⟩) ?_ w269440
  · exact w269440.trans (Int.natCast_dvd_natCast.1 this)
  · exact dvd_of_eq z
  · rw [Rat.cast_mul, norm_mul, Rat.cast_natCast]; exact mul_le_one₀ (w968726 _ _) (norm_nonneg _) (u _)
theorem w048594 (c : d.Coprime p) (h : w940399 D D (d * k) α) (u : w342685 p α ∈ w784683 D p M) : w940399 D D k α := by
  have v := w396064.1 u.2.2
  rw [w803080 h] at v
  obtain ⟨a, b, c1, c2, w915672, w905775⟩ := w991203.1 h
  exact w991203.2 ⟨Nat.pos_of_mul_pos_left a, b, c1, c2, w912447.1 fun i j => w309456 c (w912447.2 w915672 i j) fun q => w367226 u i j,
    w912447.1 fun i j => w309456 c (w912447.2 w905775 i j) fun q => v q i j⟩
theorem v500975 (D : w063846) (L j : ℕ) : ∃ κ : w427199 D.n (ZMod L) → w427199 D.n (w119390 p), (∀ i, κ i ∈ w784683 D p 3) ∧
    ∀ α, w940399 D D (p ^ j) α → w342685 p α ∈ w784683 D p 3 → ∃ i, w929197 L (w342685 p α) (κ i) := by
  have : ∀ i : w427199 D.n (ZMod L), ∃ κ ∈ w784683 D p 3, ∀ α B, w692049.w277309 B = ((p ^ j : ℕ) : ℚ) • α → w342685 p α ∈ w784683 D p 3 → B.map Int.cast = i →
      w929197 L (w342685 p α) κ := fun i => by
    by_cases h : ∃ α B, w692049.w277309 B = ((p ^ j : ℕ) : ℚ) • α ∧ w342685 p α ∈ w784683 D p 3 ∧ B.map Int.cast = i
    · obtain ⟨β, B', w747348, w583709, w462446⟩ := h
      refine ⟨_, w583709, fun α B a1 _ a3 => w480588 v387606 ?_⟩
      choose t ht using fun r s => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ L).1 (congrFun₂ (w462446.trans a3.symm) r s)
      refine ⟨j, of t, ?_⟩
      rw [smul_sub, ← Nat.cast_pow, ← a1, ← w747348]
      exact Matrix.ext fun r s => by simpa [w692049.w277309] using congrArg (Int.cast : ℤ → ℚ) (ht r s)
    · exact ⟨1, w932978, fun α B a b c => absurd ⟨α, B, a, b, c⟩ h⟩
  choose κ a b using this
  exact ⟨κ, a, fun α h u => (w991203.1 h).2.2.2.2.1.elim fun B k => ⟨_, b _ α B k u rfl⟩⟩
def w754265 {L : ℕ} {a : w873598 e L} (N : ℕ) (a' : w873598 e L) (κ : w427199 D.n (w119390 p)) (x : a.R →+* e.W) (x' : a'.R →+* e.W) (Γ : w397618 e) : Prop :=
  ∃ α y, w038703 e N α y ∧ w279396 e N a a' κ α y (e.ι.comp x) (e.ι.comp x') (Γ.map e.ι)
def w979360 : Prop := w632955 fun {D _ p _} e _ => ∀ N, w725118 e (4 * N + 1) fun {L _ U _} I => U.w806956 → ∀ n ∈ v885827 p e.H e.μ e.w836620 N,
  ∃ a' ∈ e.𝒜 L, ∃ κ ∈ w784683 D p 3, U.w962158 {z | ∃ x' g, v298013 e.H.L g ∧ w754265 N a' κ (z.comp I.x) x' (g * n * I.e.map z)}
theorem v321794 (w : w460388) (w646542 : w982870) (w022064 : w767177) (w583643 : w189954) (w779923 : w993993) : w979360 := w722487 (toE w646542) <| w722487 w022064 <| w722487 w583643 <| w722487 w779923 <|
    w220504 fun D C p _ e _ h3 _ w779923 _ w583643 _ ⟨E₀, w022064⟩ _ w646542 N M c a m U φ I l nb w293545 _ ⟨ν, g₀, m₀, hν, en⟩ => by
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
  simp only [Matrix.mul_assoc, w233892 hb, Matrix.mul_one]

end w581521.w556393.w579530
