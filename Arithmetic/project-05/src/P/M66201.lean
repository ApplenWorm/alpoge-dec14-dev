module
public import P.M06456
public import P.M44118
public import P.M28137
public import P.M14500
public import Q.M31110
public import Q.M18194

@[expose] public section

noncomputable section
namespace w439130.V.v621234
open w357961 w357961.w560388.w846893 MvPolynomial w439130.V.v756704
open w439130.w966260.Core (v827334)

namespace v349639

section Tower
variable {γ Φ B : Type} {s : ℕ} (𝓜 : v827334 γ s Φ B) (κ : v943885 Φ B s)

theorem w003590 {R : Type} [CommRing R] (v w : Φ → R) (u : Bool → Rˣ) :
    κ.w719260 𝓜 (v * w) u = κ.w719260 𝓜 v u * κ.w719260 𝓜 w 1 := by
  funext i
  rcases i with (_ | g) | (_ | i) | i <;> simp [v943885.w719260] <;> ring

theorem w987923 {R : Type} [CommRing R] (l D : ℕ) (v w : Φ → R) (u : Bool → Rˣ) :
    κ.w464261 𝓜 l D (v * w) u = κ.w464261 𝓜 l D v u * κ.w464261 𝓜 l D w 1 := by
  simp [v943885.w464261]
  ring

theorem w052488 {R : Type} [CommRing R] (l D D' : ℕ) (v : Φ → R) (u : Bool → Rˣ) :
    κ.w464261 𝓜 l (D + D') v u = κ.w464261 𝓜 l D v u * v κ.top ^ D' := by
  simp only [v943885.w464261, pow_add]
  ring

theorem w107984 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (v : Φ → R) (u : Bool → Rˣ)
    (i : v298554 Φ s) : κ.w719260 𝓜 (fun g => f (v g)) (fun b => Units.map f (u b)) i = f (κ.w719260 𝓜 v u i) := by
  rcases i with (_ | g) | (_ | i) | i <;> simp [v943885.w719260, ← map_zpow]

theorem w133941 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (l D : ℕ) (v : Φ → R) (u : Bool → Rˣ) :
    κ.w464261 𝓜 l D (fun g => f (v g)) (fun b => Units.map f (u b)) = f (κ.w464261 𝓜 l D v u) := by
  simp [v943885.w464261, ← map_inv, ← map_pow]

theorem w735360 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] (n : ℕ) {v v' : Φ → WittVector p R}
    (u : Bool → (WittVector p R)ˣ) (h : ∀ g, WittVector.truncate n (v g) = WittVector.truncate n (v' g))
    (i : v298554 Φ s) : WittVector.truncate n (κ.w719260 𝓜 v u i) = WittVector.truncate n (κ.w719260 𝓜 v' u i) := by
  rcases i with (_ | g) | (_ | i) | i <;> simp [v943885.w719260, h]

theorem w976310 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] (l D : ℕ) (v : Φ → WittVector p R)
    (u : Bool → (WittVector p R)ˣ) : (κ.w464261 𝓜 l D v u).coeff 0 = (v (𝓜.w353116 κ.frame)).coeff 0 ^ l *
      (v κ.top).coeff 0 ^ D * ((((u κ.side)⁻¹ ^ κ.N : (WittVector p R)ˣ) : WittVector p R)).coeff 0 := by
  simp only [v943885.w464261, ← WittVector.constantCoeff_apply, map_mul, map_pow]
end Tower

section Weight
variable (p : ℕ)

def w724118 {ι : Type} {dep : ι → ℕ} (a : v174850 dep) : ℤ :=
  Finsupp.weight (fun v : v973332 dep => (p : ℤ) ^ v.1.2) a

theorem w185139 {ι : Type} {dep : ι → ℕ} (a b : v174850 dep) :
    w724118 p (a + b) = w724118 p a + w724118 p b := map_add _ _ _

theorem w069780 {ι : Type} {dep : ι → ℕ} : w724118 p (0 : v174850 dep) = 0 := map_zero _

variable [Fact p.Prime]

theorem w615456 {ι : Type} (n : ℕ) (a : v174850 fun _ : ι => n) :
    v957260 p 1 a * (p : ℝ) ^ n = p * (w724118 p a : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [v957260, w724118, Finsupp.weight_apply, Finsupp.sum, Int.cast_sum, Finset.sum_mul, Finset.mul_sum,
    nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Pi.one_apply, one_mul, w269440]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring

theorem w017895 {ι : Type} {n : ℕ} (hn : 0 < n) (a : v174850 fun _ : ι => n) (k : ℝ) :
    v957260 p 1 a ≤ k ↔ (w724118 p a : ℝ) ≤ k * (p : ℝ) ^ (n - 1) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have e := w615456 p n a
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ'] at e
  have e' : (w724118 p a : ℝ) = v957260 p 1 a * (p : ℝ) ^ m :=
    mul_left_cancel₀ hp.ne' (by rw [← e]; ring)
  rw [Nat.add_sub_cancel, e']
  exact ⟨fun h => mul_le_mul_of_nonneg_right h (pow_pos hp m).le, fun h => le_of_mul_le_mul_right h (pow_pos hp m)⟩

theorem w256534 {K ι : Type} [CommRing K] {dep : ι → ℕ} (c : K) : (C c : v129527 K dep) ∈ w271546 p dep K 1 0 := by
  classical
  rw [w606670]
  intro a ha
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · rw [← h]; exact (map_zero _).le
  · exact absurd rfl ha
end Weight

section Filtration
variable (p : ℕ) [Fact p.Prime] {K : Type} [CommRing K] {Φ ι κ : Type} (n : ℕ) (N : ℝ)

def w587861 (x : ℤ) : AddSubgroup (v129527 (v129527 (v129527 K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) where
  carrier := {G | ∀ J a, (G.coeff J).coeff a ∈ w271546 p _ K 1 (N * v957260 p 1 J) ∧
    (x < w724118 p a → (G.coeff J).coeff a = 0)}
  zero_mem' := fun J a => ⟨by simp, fun _ => by simp⟩
  add_mem' := fun {G H} hG hH J a => by
    refine ⟨?_, fun h => ?_⟩
    · rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add]; exact add_mem (hG J a).1 (hH J a).1
    · rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, (hG J a).2 h, (hH J a).2 h, add_zero]
  neg_mem' := fun {G} hG J a => by
    refine ⟨?_, fun h => ?_⟩
    · rw [coeff_neg, coeff_neg]; exact neg_mem (hG J a).1
    · rw [coeff_neg, coeff_neg, (hG J a).2 h, neg_zero]

variable {p n N}

theorem w430586 {h : v129527 K fun _ : Φ => n} (hh : h ∈ w271546 p _ K 1 0) {x : ℤ} (hx : 0 ≤ x) :
    (C (C h) : v129527 (v129527 (v129527 K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈ w587861 p n N x := by
  classical
  intro J a
  rw [coeff_C]
  split_ifs with w513829
  · rw [coeff_C]
    split_ifs with ha
    · subst w513829 ha
      refine ⟨by simpa [v957260] using hh, fun h => ?_⟩
      rw [w069780] at h
      exact absurd hx (not_le.2 h)
    · exact ⟨zero_mem _, fun _ => rfl⟩
  · exact ⟨by simp, fun _ => by simp⟩

theorem w305349 {P : v129527 (v129527 K fun _ : Φ => n) fun _ : κ => n} (hP : ∀ J, P.coeff J ∈ w271546 p _ K 1 (N * v957260 p 1 J)) :
    (MvPolynomial.map C P : v129527 (v129527 (v129527 K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈ w587861 p n N 0 := by
  classical
  intro J a
  rw [coeff_map, coeff_C]
  split_ifs with ha
  · subst ha
    exact ⟨hP J, fun h => absurd h (by rw [w069780]; exact lt_irrefl 0)⟩
  · exact ⟨zero_mem _, fun _ => rfl⟩

theorem w130398 (v : v973332 fun _ : ι => n) :
    (C (X v) : v129527 (v129527 (v129527 K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈ w587861 p n N ((p : ℤ) ^ v.1.2) := by
  classical
  intro J a
  rw [coeff_C]
  split_ifs with w513829
  · subst w513829
    rw [coeff_X]
    split_ifs with ha
    · exact ⟨by simpa [v957260] using w256534 p (1 : K),
        fun h => absurd h (by subst ha; simp [w724118, Finsupp.weight_single])⟩
    · exact ⟨zero_mem _, fun _ => rfl⟩
  · exact ⟨by simp, fun _ => by simp⟩

variable (p n N) in
def w576041 : w548559.w560912 (v129527 (v129527 (v129527 K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) where
  F := w587861 p n N
  one := by simpa using w430586 (ι := ι) (κ := κ) (N := N) (w256534 p (1 : K)) le_rfl
  mul := by
    classical
    intro x y G H hG hH J a
    rw [coeff_mul, coeff_sum]
    refine ⟨sum_mem fun q hq => ?_, fun h => Finset.sum_eq_zero fun q hq => ?_⟩
    · rw [coeff_mul]
      refine sum_mem fun r _ => ?_
      have w513829 := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
      have := w294710 (hG q.1 r.1).1 (hH q.2 r.2).1
      rwa [← mul_add, ← w763942, w513829] at this
    · rw [coeff_mul]
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hr, w185139] at h
      rcases lt_or_ge x (w724118 p r.1) with h1 | h1
      · rw [(hG q.1 r.1).2 h1, zero_mul]
      · rw [(hH q.2 r.2).2 (by linarith), mul_zero]

theorem w909709 : Monotone (w576041 (K := K) (Φ := Φ) (ι := ι) (κ := κ) p n N).F :=
  fun _ _ hxy _ hG J a => ⟨(hG J a).1, fun h => (hG J a).2 (lt_of_le_of_lt hxy h)⟩

theorem w513544 (c : K) :
    algebraMap K (v129527 (v129527 (v129527 K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) c ∈ (w576041 p n N).F 0 := by
  have : algebraMap K (v129527 (v129527 (v129527 K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) c = C (C (C c)) := rfl
  rw [this]
  exact w430586 (w256534 p c) le_rfl

theorem w821464 {S : Type} [CommRing S] (Ψ : w548559.w560912 S) {a : S} (ha : a ∈ Ψ.F 0) (r : ℕ) : a ^ r ∈ Ψ.F 0 := by
  induction r with
  | zero => simpa using Ψ.one
  | succ r ih => simpa [pow_succ] using Ψ.mul ih ha
end Filtration

section Universal
variable (p : ℕ) [Fact p.Prime] {K : Type} [CommRing K] {γ Φ B : Type} {s : ℕ} (𝓜 : v827334 γ s Φ B)
  (κ : v943885 Φ B s) (n : ℕ)

def w551851 (ρ : w300491 p Φ (v129527 (v129527 K fun _ : Φ => n) fun _ : Fin s => n)) :
    w300491 p Φ (v129527 (v129527 (v129527 K fun _ : Φ => n) fun _ : v298554 Φ s => n) fun _ : Fin s => n) :=
  fun f => 1 + WittVector.map (MvPolynomial.map C) (ρ f)

def w589439 : w300491 p (v298554 Φ s) (v129527 (v129527 (v129527 K fun _ : Φ => n) fun _ : v298554 Φ s => n) fun _ : Fin s => n) :=
  w300491.map C (w317477 p (fun _ : v298554 Φ s => n) (v129527 K fun _ : Φ => n))

def w452634 (l E : ℕ) (ρ : w300491 p Φ (v129527 (v129527 K fun _ : Φ => n) fun _ : Fin s => n)) (R : v129527 K fun _ : v298554 Φ s => n) :
    v129527 (v129527 (v129527 K fun _ : Φ => n) fun _ : v298554 Φ s => n) fun _ : Fin s => n :=
  (κ.w464261 𝓜 l E (w551851 p n ρ) 1).coeff 0 ^ p ^ (n - 1) * ev K _ (w589439 p n * κ.w719260 𝓜 (w551851 p n ρ) 1) R

variable {p} in
theorem w902890 {S : Type} [CommRing S] {Ψ : w548559.w560912 S} {m : ℕ} {w : Φ → WittVector p S}
    (hw : ∀ f, w548559.w265716 Ψ 0 m (w f)) (i : v298554 Φ s) : w548559.w265716 Ψ 0 m (κ.w719260 𝓜 w 1 i) := by
  rcases i with (_ | g) | (_ | i) | i
  · simpa [v943885.w719260] using hw (𝓜.inv κ.top)
  · simpa [v943885.w719260] using (hw g).mul (hw (𝓜.inv κ.top))
  · simpa [v943885.w719260] using (w548559.w265716.v122109 : w548559.w265716 Ψ 0 m (1 : WittVector p S))
  · simpa [v943885.w719260] using hw (𝓜.fr κ.frame i)
  · simpa [v943885.w719260] using hw (𝓜.inv (𝓜.fr κ.frame i))

variable {p κ n} in
theorem w790387 (hn : 0 < n) (N : ℝ) (ρ : w300491 p Φ (v129527 (v129527 K fun _ : Φ => n) fun _ : Fin s => n))
    (hρ : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ w271546 p _ K 1 (N * v957260 p 1 J)) (l E k : ℕ)
    (R : v129527 K fun _ : v298554 Φ s => n) (hR : R ∈ w271546 p _ K 1 k) :
    w452634 p 𝓜 κ n l E ρ R ∈ (w576041 p n N).F ((k : ℤ) * (p : ℤ) ^ (n - 1)) := by
  set Ψ := w576041 (K := K) (Φ := Φ) (ι := v298554 Φ s) (κ := Fin s) p n N
  have hw : ∀ f, w548559.w265716 Ψ 0 (n - 1) (w551851 p n ρ f) := fun f =>
    w548559.w265716.v122109.add fun j hj => by
      rw [WittVector.map_coeff, zero_mul]
      exact w305349 (hρ f j (by omega))
  have w512847 : ∀ i, w548559.w265716 Ψ 1 (n - 1) (w589439 p n i) := fun i j hj => by
    rw [w589439, w300491.map, WittVector.map_coeff, w711854.w181528 (by omega : j < n), one_mul]
    exact w130398 _
  have hg : w548559.w265716 Ψ 0 (n - 1) (κ.w464261 𝓜 l E (w551851 p n ρ) 1) := by
    simp only [v943885.w464261, Pi.one_apply, inv_one, one_pow, Units.val_one, mul_one]
    exact (((hw _).pow l).mul ((hw _).pow E)).v712382 (by ring)
  have w640775 : (κ.w464261 𝓜 l E (w551851 p n ρ) 1).coeff 0 ^ p ^ (n - 1) ∈ Ψ.F 0 :=
    w821464 Ψ (by simpa using hg 0 (Nat.zero_le _)) _
  have hz : ∀ i, w548559.w265716 Ψ 1 (n - 1) (w589439 p n i * κ.w719260 𝓜 (w551851 p n ρ) 1 i) := fun i =>
    ((w512847 i).mul (w902890 𝓜 κ hw i)).v712382 (by ring)
  have w000881 : ev K _ (w589439 p n * κ.w719260 𝓜 (w551851 p n ρ) 1) R ∈ Ψ.F ((k : ℤ) * (p : ℤ) ^ (n - 1)) := by
    refine w548559.w560912.w380315 Ψ w909709 w513544 (fun v => (p : ℤ) ^ v.1.2) _ _ R (fun v _ => ?_)
      fun a ha => ?_
    · have := hz v.1.1 v.1.2 (by have h := v.2; change _ < n at h; omega)
      rw [one_mul] at this
      exact this
    · have := (w017895 p hn a k).1 (w606670.1 hR a ha)
      change w724118 p a ≤ _
      exact_mod_cast this
  unfold w452634
  simpa only [zero_add] using Ψ.mul w640775 w000881
end Universal

section Clear
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharP K p] {γ Φ B : Type} [Fintype Φ] {s : ℕ}
  (𝓜 : v827334 γ s Φ B) (κ : v943885 Φ B s)

def w591611 (n : ℕ) : v129527 K (fun _ : Option Φ => n) →ₐ[K] v129527 K fun _ : v298554 Φ s => n :=
  ev K _ fun o => w317477 p (fun _ : v298554 Φ s => n) K (Sum.inl o)

variable {p} in
theorem w805980 {n : ℕ} {S : Type} [CommRing S] [Algebra K S] (z : w300491 p (v298554 Φ s) S)
    (X : v129527 K fun _ : Option Φ => n) : ev K _ z (w591611 p n X) = ev K _ (fun o => z (Sum.inl o)) X := by
  have h : (ev K _ z).comp (w591611 (s := s) p n) = ev K _ (fun o => z (Sum.inl o)) := by
    refine algHom_ext fun v => ?_
    simp only [AlgHom.comp_apply, w591611, w695311]
    rw [w711854.w181528 (dep := fun _ : v298554 Φ s => n) (l := Sum.inl v.1.1) v.2, w695311]
    rfl
  exact DFunLike.congr_fun h X

variable {p} in
theorem w968744 {n : ℕ} (hn : 0 < n) {X : v129527 K fun _ : Option Φ => n} {c : ℝ} (hX : X ∈ w271546 p _ K 1 c) :
    w591611 (s := s) p n X ∈ w271546 p _ K 1 c := by
  have h : aeval (fun v : v973332 (fun _ : Option Φ => n) =>
      (w317477 p (fun _ : v298554 Φ s => n) K (Sum.inl v.1.1)).coeff v.1.2) X ∈
      (w548559.w178168 K fun v : v973332 (fun _ : v298554 Φ s => n) => (p : ℤ) ^ v.1.2).F ⌊c * (p : ℝ) ^ (n - 1)⌋ := by
    refine w548559.w560912.w380315 _ (w548559.w957124 _) (fun a => by rw [MvPolynomial.algebraMap_eq]; exact w548559.w789809 _ a)
      (fun v : v973332 (fun _ : Option Φ => n) => (p : ℤ) ^ v.1.2) _ _ X (fun v _ => ?_) fun a ha => ?_
    · rw [w711854.w181528 v.2]
      exact w548559.w901833 _ _
    · exact Int.le_floor.2 (by exact_mod_cast (w017895 p hn a c).1 (w606670.1 hX a ha))
  have e : w591611 (s := s) p n X = aeval (fun v : v973332 (fun _ : Option Φ => n) =>
      (w317477 p (fun _ : v298554 Φ s => n) K (Sum.inl v.1.1)).coeff v.1.2) X := rfl
  rw [e, w606670]
  intro b hb
  rw [w017895 p hn]
  exact (Int.cast_le.2 (h b hb)).trans (Int.floor_le _)

variable {p 𝓜 κ} in
theorem w719900 (clear : w309416) {n : ℕ} (hn : 0 < n) (c k : ℕ)
    (H : v129527 (v129527 K fun _ : Φ => n) fun _ : v298554 Φ s => n)
    (hH : ∀ a, H.coeff a ∈ w271546 p _ K 1 c ∧ ((k : ℤ) * (p : ℤ) ^ (n - 1) < w724118 p a → H.coeff a = 0)) :
    ∃ R' : v129527 K (fun _ : v298554 Φ s => n), R' ∈ w271546 p _ K 1 (k + n * c : ℕ) ∧
      ∀ (S : Type) [CommRing S] [Algebra K S] (v : w300491 p Φ S) (u : Bool → (WittVector p S)ˣ),
        ev K _ (κ.w719260 𝓜 v u) R' = ((v (𝓜.inv κ.top)).coeff 0 ^ p ^ (n - 1)) ^ (n * c) *
          aevalTower (ev K _ v) (fun x => (κ.w719260 𝓜 v u x.1.1).coeff x.1.2) H := by
  classical
  have hc := fun (h : v129527 K fun _ : Φ => n) (hh : h ∈ w271546 p _ K 1 c) => clear p K Φ n c h hn hh
  choose w007812 w914978 w325312 using hc
  refine ⟨∑ a ∈ H.support, monomial a 1 * w591611 p n (w007812 (H.coeff a) (hH a).1), sum_mem fun a ha => ?_, ?_⟩
  · have hk : v957260 p 1 a ≤ k := by
      rw [w017895 p hn]
      by_contra h'
      exact mem_support_iff.1 ha ((hH a).2 (by exact_mod_cast not_le.1 h'))
    have h1 : (monomial a 1 : v129527 K fun _ : v298554 Φ s => n) ∈ w271546 p _ K 1 k := by
      rw [w606670]
      intro b hb
      rw [support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hb
      rw [hb]
      exact hk
    have h2 := w968744 (s := s) hn (c := ((n * c : ℕ) : ℝ))
      (w606670.2 fun b hb => le_of_eq (w423200.1 (w914978 (H.coeff a) (hH a).1) b hb))
    simpa using w294710 h1 h2
  · intro S _ _ v u
    have hm : ∀ (a : v174850 fun _ : v298554 Φ s => n) (r : v129527 K fun _ : Φ => n),
        aevalTower (ev K _ v) (fun x => (κ.w719260 𝓜 v u x.1.1).coeff x.1.2) (monomial a r) =
          ev K _ v r * ev K _ (κ.w719260 𝓜 v u) (monomial a 1) := fun a r => by
      change eval₂ (ev K (fun _ : Φ => n) v).toRingHom (fun x : v973332 (fun _ : v298554 Φ s => n) =>
        (κ.w719260 𝓜 v u x.1.1).coeff x.1.2) (monomial a r) = _
      simp only [eval₂_monomial, ev, aeval_monomial, map_one, one_mul]
      rfl
    rw [map_sum]
    conv_rhs => rw [H.as_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e : (fun o : Option Φ => κ.w719260 𝓜 v u (Sum.inl o)) = fun o => o.elim 1 v * v (𝓜.inv κ.top) := rfl
    rw [map_mul, w805980, e, w325312 _ _ S (v (𝓜.inv κ.top)) v, hm]
    ring
end Clear

end v349639
end w439130.V.v621234
