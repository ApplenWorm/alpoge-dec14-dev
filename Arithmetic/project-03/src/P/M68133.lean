module
public import P.M00268
public import P.M15478

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial w121505

section w057328

def w579509 (u : ℕ) : ℕ := (u + 2) ^ (2 * u + 2)

def w685934 (M k : ℕ) : ℕ := w579509^[k] M

private theorem w082152 {u e : ℕ} (he : e ≤ 2 * u + 2) : (u + 2) ^ e ≤ w579509 u :=
  Nat.pow_le_pow_right (by omega) he

private theorem w784014 (u : ℕ) : u ≤ w579509 u :=
  le_trans (by rw [pow_one]; omega) (w082152 (u := u) (e := 1) (by omega))

private theorem w583291 (M : ℕ) : w685934 M 0 = M := rfl

private theorem w442955 (M k : ℕ) : w685934 M (k + 1) = w579509 (w685934 M k) :=
  Function.iterate_succ_apply' w579509 k M

private theorem w546558 (M : ℕ) {k k' : ℕ} (h : k ≤ k') : w685934 M k ≤ w685934 M k' :=
  (monotone_nat_of_le_succ fun j => by rw [w442955]; exact w784014 _) h

private theorem w492244 (M k : ℕ) : M ≤ w685934 M k :=
  w546558 M (Nat.zero_le k)

private theorem w942801 {s t u : ℕ} (hs : s ≤ u) (ht : t ≤ u) : s + t ≤ w579509 u :=
  le_trans (by nlinarith) (w082152 (u := u) (e := 2) (by omega))

private theorem w005426 {s t u : ℕ} (hs : s ≤ u) (ht : t ≤ u) :
    (s + 1) * (t + 1) ≤ w579509 u :=
  le_trans (by nlinarith [Nat.mul_le_mul hs ht]) (w082152 (u := u) (e := 2) (by omega))

private theorem w053487 {s t u : ℕ} (hs : s ≤ u) (ht : t ≤ u) : s * t ≤ w579509 u :=
  le_trans (by nlinarith) (w005426 hs ht)

private theorem w207838 {s t u : ℕ} (hs : s ≤ u) (ht : t ≤ u) : s ^ t ≤ w579509 u :=
  (Nat.pow_le_pow_left (by omega) t).trans (w082152 (by omega))

private theorem w718688 {s t r u : ℕ} (hs : s ≤ u) (ht : t ≤ u) (hr : r ≤ u) :
    s * (t + 1) ^ r ≤ w579509 u :=
  calc s * (t + 1) ^ r ≤ (u + 2) * (u + 2) ^ u :=
        Nat.mul_le_mul (by omega)
          ((Nat.pow_le_pow_left (by omega) r).trans (Nat.pow_le_pow_right (by omega) hr))
    _ = (u + 2) ^ (u + 1) := by ring
    _ ≤ w579509 u := w082152 (by omega)

private theorem w450243 {s t u : ℕ} (hs : s ≤ u) (ht : t ≤ u) :
    t.factorial * s ^ t ≤ w579509 u :=
  calc t.factorial * s ^ t ≤ (u + 2) ^ u * (u + 2) ^ u :=
        Nat.mul_le_mul ((Nat.factorial_le_pow t).trans ((Nat.pow_le_pow_left (by omega) t).trans
          (Nat.pow_le_pow_right (by omega) ht)))
          ((Nat.pow_le_pow_left (by omega) t).trans (Nat.pow_le_pow_right (by omega) ht))
    _ = (u + 2) ^ (2 * u) := by ring
    _ ≤ w579509 u := w082152 (by omega)

private theorem w393405 : Primrec w579509 := by
  have w462571 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  exact (w462571.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 2))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
      (Primrec.const 2))).of_eq fun u => rfl

private theorem w929426 (k : ℕ) : Primrec (w579509^[k]) := by
  induction k with
  | zero => rw [Function.iterate_zero]; exact Primrec.id
  | succ k ih => rw [Function.iterate_succ']; exact w393405.comp ih

end w057328

section w183950

variable {σ : Type*} {M k : ℕ}

private def w312816 (M k : ℕ) (p : MvPolynomial σ ℤ) : Prop :=
  w999295 (w685934 M k) (w685934 M k) p

private def w326528 (M k : ℕ) (P : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  w973273 (w685934 M k) (w685934 M k) P

private theorem w312816.mono {p : MvPolynomial σ ℤ} (h : w312816 M k p) {k' : ℕ} (hk : k ≤ k') :
    w312816 M k' p :=
  w999295.mono h (w546558 M hk) (w546558 M hk)

private theorem w326528.mono {P : Polynomial (MvPolynomial σ ℤ)} (h : w326528 M k P) {k' : ℕ}
    (hk : k ≤ k') : w326528 M k' P :=
  w973273.mono h (w546558 M hk) (w546558 M hk)

private theorem w312816.X (hM : 2 ≤ M) (i : σ) : w312816 M 0 (MvPolynomial.X i : MvPolynomial σ ℤ) :=
  (w999295.X i).mono (by rw [w583291]; omega) (by rw [w583291]; omega)

private theorem w312816.v122109 (hM : 2 ≤ M) : w312816 M k (1 : MvPolynomial σ ℤ) :=
  (w999295.v122109 _).mono le_rfl ((by omega : 1 ≤ M).trans (w492244 M k))

private theorem w312816.add {p q : MvPolynomial σ ℤ} (hp : w312816 M k p) (hq : w312816 M k q) :
    w312816 M (k + 1) (p + q) := by
  unfold w312816 at *; rw [w442955]
  exact (hp.add hq).mono (max_le (w784014 _) (w784014 _)) (w942801 le_rfl le_rfl)

private theorem w312816.v121055 {p q : MvPolynomial σ ℤ} (hp : w312816 M k p) (hq : w312816 M k q) :
    w312816 M (k + 1) (p - q) := by
  unfold w312816 at *; rw [w442955]
  exact (hp.v121055 hq).mono (max_le (w784014 _) (w784014 _)) (w942801 le_rfl le_rfl)

private theorem w312816.mul {p q : MvPolynomial σ ℤ} (hp : w312816 M k p) (hq : w312816 M k q) :
    w312816 M (k + 1) (p * q) := by
  unfold w312816 at *; rw [w442955]
  exact (hp.mul hq).mono (w942801 le_rfl le_rfl) (w053487 le_rfl le_rfl)

private theorem w312816.pow {p : MvPolynomial σ ℤ} (hp : w312816 M k p) {n : ℕ}
    (hn : n ≤ w685934 M k) : w312816 M (k + 1) (p ^ n) := by
  unfold w312816 at *; rw [w442955]
  exact (hp.pow n).mono (w053487 hn le_rfl) (w207838 le_rfl hn)

private theorem w312816.v227210 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hs : s.card ≤ w685934 M k) (h : ∀ i ∈ s, w312816 M k (f i)) :
    w312816 M (k + 1) (∏ i ∈ s, f i) := by
  unfold w312816 at *; rw [w442955]
  exact (w999295.v227210 s f h).mono (w053487 hs le_rfl) (w207838 le_rfl hs)

private theorem w312816.det {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n (MvPolynomial σ ℤ))
    (hn : Fintype.card n ≤ w685934 M k) (h : ∀ i j, w312816 M k (A i j)) :
    w312816 M (k + 1) A.det := by
  unfold w312816 at *; rw [w442955]
  exact (w999295.det A h).mono (w053487 hn le_rfl)
    (w450243 le_rfl hn)

private theorem w312816.w506967 {ι : Type} (T : ι → Prop) [DecidablePred T] (n : ι)
    {E : MvPolynomial ι ℤ} (h : w312816 M k E) : w312816 M (k + 1) (w506967 T n E) := by
  unfold w312816 at *; rw [w442955]
  exact (h.w506967 T n).mono (by rw [two_mul]; exact w942801 le_rfl le_rfl) (w784014 _)

private theorem w312816.w784842 {ι : Type} (T : ι → Prop) [DecidablePred T] (n : ι) {K : ℕ}
    {E : MvPolynomial ι ℤ} (h : w312816 M k E) (hK : K ≤ w685934 M k) :
    w312816 M (k + 1) (w784842 T n K E) := by
  unfold w312816 at *; rw [w442955]
  exact (h.w784842 T n K).mono (w942801 le_rfl hK) (w784014 _)

private theorem w326528.coeff {P : Polynomial (MvPolynomial σ ℤ)} (h : w326528 M k P) (n : ℕ) :
    w312816 M k (P.coeff n) :=
  w973273.coeff h n

private theorem w326528.C {p : MvPolynomial σ ℤ} (h : w312816 M k p) : w326528 M k (Polynomial.C p) :=
  w973273.C h

private theorem w326528.X (hM : 2 ≤ M) : w326528 M k (Polynomial.X : Polynomial (MvPolynomial σ ℤ)) :=
  w973273.X.mono ((by omega : 1 ≤ M).trans (w492244 M k))
    ((by omega : 1 ≤ M).trans (w492244 M k))

private theorem w326528.v235622 (hM : 2 ≤ M) {n : ℕ} (hn : n ≤ w685934 M k) :
    w326528 M k (Polynomial.X ^ n : Polynomial (MvPolynomial σ ℤ)) :=
  (w973273.X.pow n).mono (by rw [mul_one]; exact hn)
    (by rw [one_pow]; exact (by omega : 1 ≤ M).trans (w492244 M k))

private theorem w326528.add {P Q : Polynomial (MvPolynomial σ ℤ)} (hP : w326528 M k P)
    (hQ : w326528 M k Q) : w326528 M (k + 1) (P + Q) := by
  unfold w326528 at *; rw [w442955]
  exact (hP.add hQ).mono (max_le (w784014 _) (w784014 _)) (w942801 le_rfl le_rfl)

private theorem w326528.v121055 {P Q : Polynomial (MvPolynomial σ ℤ)} (hP : w326528 M k P)
    (hQ : w326528 M k Q) : w326528 M (k + 1) (P - Q) := by
  unfold w326528 at *; rw [w442955]
  exact (hP.v121055 hQ).mono (max_le (w784014 _) (w784014 _)) (w942801 le_rfl le_rfl)

private theorem w326528.mul {P Q : Polynomial (MvPolynomial σ ℤ)} (hP : w326528 M k P)
    (hQ : w326528 M k Q) : w326528 M (k + 1) (P * Q) := by
  unfold w326528 at *; rw [w442955]
  exact (hP.mul hQ).mono (w942801 le_rfl le_rfl) (w053487 le_rfl le_rfl)

private theorem w326528.pow {P : Polynomial (MvPolynomial σ ℤ)} (hP : w326528 M k P) {n : ℕ}
    (hn : n ≤ w685934 M k) : w326528 M (k + 1) (P ^ n) := by
  unfold w326528 at *; rw [w442955]
  exact (hP.pow n).mono (w053487 hn le_rfl) (w207838 le_rfl hn)

private theorem w326528.v078602 {ι : Type*} (s : Finset ι) (f : ι → Polynomial (MvPolynomial σ ℤ))
    (hs : s.card ≤ w685934 M k) (h : ∀ i ∈ s, w326528 M k (f i)) :
    w326528 M (k + 1) (∑ i ∈ s, f i) := by
  unfold w326528 at *; rw [w442955]
  exact (w973273.v078602 s f h).mono (w784014 _) (w053487 hs le_rfl)

private theorem w326528.v367928 {P : Polynomial (MvPolynomial σ ℤ)} (hP : w326528 M k P) :
    w326528 M (k + 1) (Polynomial.derivative P) := by
  unfold w326528 at *; rw [w442955]
  exact hP.v367928.mono (w784014 _) (w053487 le_rfl le_rfl)

private theorem w326528.comp {P Q : Polynomial (MvPolynomial σ ℤ)} (hP : w326528 M k P)
    (hQ : w326528 M k Q) : w326528 M (k + 1) (P.comp Q) := by
  unfold w326528 at *; rw [w442955]
  exact (hP.comp hQ).mono (le_trans (by nlinarith) (w005426 le_rfl le_rfl))
    (w718688 le_rfl le_rfl le_rfl)

private theorem w326528.v439107 {P c : Polynomial (MvPolynomial σ ℤ)} (hc : c.Monic)
    (hcs : w326528 M k c) (hP : w326528 M k P) : w326528 M (k + 1) (P %ₘ c) := by
  unfold w326528 at *; rw [w442955]
  exact (w973273.v439107 hc hcs hP).mono (w005426 le_rfl le_rfl)
    (w718688 le_rfl le_rfl le_rfl)

private theorem w326528.aeval {τ : Type*} [Finite τ] {G : MvPolynomial τ ℤ}
    {x : τ → Polynomial (MvPolynomial σ ℤ)} (hG : w312816 M k G) (hx : ∀ v, w326528 M k (x v)) :
    w326528 M (k + 1) (MvPolynomial.aeval x G) := by
  have := Fintype.ofFinite τ
  unfold w326528 w312816 at *; rw [w442955]
  exact (w973273.aeval G x hx).mono (w053487 hG.1 le_rfl)
    (w718688 hG.2 le_rfl hG.1)

private theorem w312816.w483221 {p : MvPolynomial σ ℤ} (h : w312816 M k p) :
    p.totalDegree ≤ w685934 M k ∧ ∀ m, |p.coeff m| ≤ (w685934 M k : ℤ) :=
  ⟨h.1, fun m => w999295.w507271 h m⟩

end w183950

section Elements

variable {𝒞 : Cone} {d₀ d' M : ℕ}

private theorem w371435 {σ : Type*} {n : ℕ} (hn : n ≤ M)
    (v : Fin n → MvPolynomial σ ℤ) (w573381 : ∀ i, w312816 M 0 (v i)) :
    w326528 M 1 (∑ i : Fin n, Polynomial.C (v i) * Polynomial.X ^ (i : ℕ)) := by
  refine w326528.v078602 _ _ (by rw [Finset.card_univ, Fintype.card_fin, w583291]; exact hn)
    fun i _ => ?_
  exact (w973273.w895101 (w573381 i) i).mono
    (max_le le_rfl (by rw [w583291]; have := i.2; omega)) le_rfl

private theorem w770288 (hM : 2 ≤ M) (hd' : d' ≤ M) (f : Fin d' → w121505 𝒞 d₀ d') :
    w326528 M 1 (w591450 fun k => (X (f k) : w433030 𝒞 d₀ d')) :=
  w371435 hd' _ fun _ => w312816.X hM _

private theorem w613115 (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (c : Bool) :
    w326528 M 2 (w335294 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) :=
  ((w326528.v235622 hM (by rw [w583291]; exact hd₀)).mono (by norm_num)).add
    (w371435 hd₀ _ fun _ => w312816.X hM _)

private theorem w657625 (hM : 2 ≤ M) (hd' : d' ≤ M) (c : Bool) :
    w326528 M 2 (w026991 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) :=
  ((w326528.v235622 hM (by rw [w583291]; exact hd')).mono (by norm_num)).add
    (w371435 hd' _ fun _ => w312816.X hM _)

private theorem w517687 (c : Bool) : (w026991 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic :=
  Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

private theorem w610390 (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (hd' : d' ≤ M) (c : Bool)
    (f : Fin d₀ → w121505 𝒞 d₀ d') :
    w326528 M 4 (w130527 c fun k => (X (f k) : w433030 𝒞 d₀ d')) := by
  refine w326528.v078602 _ _ ?_ fun k _ => ?_
  · rw [Finset.card_univ, Fintype.card_fin]; exact hd₀.trans (w492244 M 3)
  · exact ((w326528.C (w312816.X hM _)).mono (by norm_num)).mul
      ((w770288 hM hd' _).pow ((le_of_lt k.2).trans (hd₀.trans (w492244 M 1))))

private theorem w365936 (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (hd' : d' ≤ M) (c : Bool)
    (v : 𝒞.θ ⊕ 𝒞.η) : w326528 M 4 (w650741 (d₀ := d₀) (d' := d') c v) := by
  rcases v with a | j
  · exact w610390 hM hd₀ hd' c _
  · exact (w770288 hM hd' _).mono (by norm_num)

private theorem w027618 (hM : 2 ≤ M) (hd' : d' ≤ M) {k : ℕ} (hk : 2 ≤ k) (c : Bool)
    {h : Polynomial (w433030 𝒞 d₀ d')} (hh : w326528 M k h) (i : Fin d') :
    w312816 M (k + 1) (w208096 c h i) :=
  (w326528.v439107 (w517687 c) ((w657625 hM hd' c).mono hk) hh).coeff i

private theorem w812572 {k : ℕ} {E : w433030 𝒞 d₀ d'} (hE : w312816 M k E) :
    w312816 M (k + 3) (w146543 E) :=
  ((hE.w506967 _ _).w506967 _ _).w506967 _ _

private theorem w407520 (hM : 2 ≤ M) (hd' : d' ≤ M) {k : ℕ} (hk : 2 ≤ k) (c : Bool)
    {h : Polynomial (w433030 𝒞 d₀ d')} (hh : w326528 M k h) :
    w312816 M (k + 3) (w880696 (w026991 c) d' h) := by
  refine w312816.det _ ?_ fun i j => ?_
  · rw [Fintype.card_fin]; exact hd'.trans (w492244 M _)
  · exact (w326528.v439107 (w517687 c) ((w657625 hM hd' c).mono (by omega))
      ((w326528.v235622 hM ((le_of_lt j.2).trans (hd'.trans (w492244 M k)))).mul hh)).coeff i

private theorem w951543 {τ : Type*} [Fintype τ] {N : ℕ} (hM : 2 ≤ M) (hN : N ≤ M)
    (hτ : Fintype.card τ ≤ 2 * M) {p : MvPolynomial τ ℤ} (hD : p.totalDegree ≤ N)
    (hB : ∀ m, |p.coeff m| ≤ (N : ℤ)) : w312816 M 3 p := by
  have h := w999295.w378391 hD hB
  have h1 : N + 1 ≤ w685934 M 1 := by
    rw [w442955, w583291]; exact w942801 hN (by omega)
  have h2 : Fintype.card τ ≤ w685934 M 1 := by
    rw [w442955, w583291, two_mul] at *
    exact hτ.trans (w942801 le_rfl le_rfl)
  have h3 : (N + 1) ^ Fintype.card τ ≤ w685934 M 2 := by
    rw [w442955]; exact w207838 h1 h2
  have h4 : N ≤ w685934 M 2 := hN.trans (w492244 M 2)
  refine h.mono (hN.trans (w492244 M 3)) ?_
  rw [w442955]; exact w053487 h3 h4

end Elements

section w161533

variable {𝒞 : Cone} {d₀ d' M : ℕ}

private theorem w665530 (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (hd' : d' ≤ M) {g : ℕ}
    (hg : g ≤ M) (hΦ : Fintype.card 𝒞.Φ ≤ M) {w083519 : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)}
    (w480907 : ∀ G ∈ w083519, w312816 M 4 G) (hW : ∀ f, w312816 M 4 (𝒞.W f)) (c : Bool)
    (i : w115266 𝒞 d' w083519) :
    w312816 M 10 (w067669 (d₀ := d₀) w083519 g c i) := by
  rcases i with k | ⟨G, k⟩ | k
  · exact (w027618 hM hd' (by norm_num) c
      ((w613115 hM hd₀ c).comp ((w770288 hM hd' _).mono (by norm_num))) k).mono
      (by norm_num)
  · exact (w027618 hM hd' (by norm_num) c
      (w326528.aeval (w480907 G.1 G.2) (w365936 hM hd₀ hd' c)) k).mono (by norm_num)
  · refine w027618 hM hd' (by norm_num) c (w326528.v121055 ?_ ?_) k
    · refine w326528.v078602 _ _ ?_ fun f _ => ?_
      · rw [Finset.card_univ]; exact hΦ.trans (w492244 M 7)
      · exact ((w770288 hM hd' _).mono (by norm_num)).mul
          ((w326528.aeval (hW f) (w365936 hM hd₀ hd' c)).pow (hg.trans (w492244 M 5)))
    · exact ((w770288 hM hd' _).pow (hg.trans (w492244 M 1))).mono (by norm_num)

private theorem w691130 (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (hd' : d' ≤ M)
    (hwt : ∀ v, 𝒞.v668546 v ≤ M) (i : w156223 𝒞 d') :
    w312816 M 8 (w897279 (d₀ := d₀) i) := by
  rcases i with k | k | ⟨v, k⟩
  · exact (w027618 hM hd' (by norm_num) true
      ((w657625 hM hd' false).comp ((w770288 hM hd' _).mono (by norm_num))) k).mono
      (by norm_num)
  · exact (w027618 hM hd' (by norm_num) true
      (((w770288 hM hd' _).comp (w770288 hM hd' _)).v121055
        ((w326528.X hM).mono le_rfl)) k).mono (by norm_num)
  · refine w027618 hM hd' (by norm_num) true (w326528.v121055 ?_ ?_) k
    · exact ((w365936 hM hd₀ hd' false v).comp
        ((w770288 hM hd' _).mono (by norm_num))).mono (by norm_num)
    · exact ((w610390 hM hd₀ hd' true _).pow
        ((hwt v).trans (w492244 M 4))).mul
        ((w365936 hM hd₀ hd' true v).mono (by norm_num))

private theorem w727808 (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (hd' : d' ≤ M) {g a : ℕ}
    (hga : g * a ≤ w685934 M 5) (c : Bool) :
    w312816 M 9 (w897317 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g a c) :=
  w407520 hM hd' (by norm_num) c
    (((((w613115 hM hd₀ c).v367928).comp ((w770288 hM hd' _).mono (by norm_num))).mul
      ((w770288 hM hd' _).mono (by norm_num))).pow hga)

private theorem w238427 (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (hd' : d' ≤ M) :
    w312816 M 7 (w316890 (𝒞 := 𝒞) (d₀ := d₀) (d' := d')) :=
  w407520 hM hd' (by norm_num) true (w610390 hM hd₀ hd' true _)

private theorem w140727 {k : ℕ} {E E' : w433030 𝒞 d₀ d'} (hE : w312816 M k E)
    (w745764 : w312816 M k E') : w312816 M (k + 3) (w533594 E E') := by
  have hK : ∀ (T : w121505 𝒞 d₀ d' → Prop) [DecidablePred T] j, k ≤ j →
      max (w554088 T E) (w554088 T E') ≤ w685934 M j := fun T _ j hj =>
    max_le ((w672961 T E).trans (hE.1.trans (w546558 M hj)))
      ((w672961 T E').trans (w745764.1.trans (w546558 M hj)))
  exact ((hE.w784842 _ _ (hK _ k le_rfl)).w784842 _ _ (hK _ (k + 1) (by omega))).w784842 _ _
    (hK _ (k + 2) (by omega))

private theorem w627352 (𝒞 : Cone) (g e a : ℕ) :
    (w546809 (𝒞 := 𝒞) g e a).toNat ≤ a * e + 1 ∧
      (-(w546809 (𝒞 := 𝒞) g e a)).toNat ≤ a * g * 𝒞.k₁ := by
  unfold w546809
  have h1 : (0 : ℤ) ≤ a * g * 𝒞.k₁ := by positivity
  have h2 : (0 : ℤ) ≤ a * e := by positivity
  constructor <;> (rw [Int.toNat_le]; push_cast; nlinarith)

private theorem w522967 (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (hd' : d' ≤ M) {g e a a' : ℕ}
    (hg : g ≤ M) (he : e ≤ M) (ha : a ≤ M) (ha' : a' ≤ M) (hk₁ : 𝒞.k₁ ≤ M) (i : Fin 3) :
    w312816 M 16 (w332275 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) := by
  have hga : g * a ≤ w685934 M 5 := by
    refine le_trans ?_ (w546558 M (by norm_num : 1 ≤ 5))
    rw [w442955, w583291]; exact w053487 hg ha
  have h2 : w685934 M 1 ≤ w685934 M 7 := w546558 M (by norm_num)
  have w535100 : a * g ≤ w685934 M 1 := by
    rw [w442955, w583291]; exact w053487 ha hg
  have hw := w627352 𝒞 g e a
  have hneg : (-(w546809 (𝒞 := 𝒞) g e a)).toNat ≤ w685934 M 7 := by
    refine hw.2.trans (le_trans ?_ (w546558 M (by norm_num : 2 ≤ 7)))
    rw [w442955]; exact w053487 w535100 (hk₁.trans (w492244 M 1))
  have hpos : (w546809 (𝒞 := 𝒞) g e a).toNat ≤ w685934 M 7 := by
    refine hw.1.trans (le_trans ?_ (w546558 M (by norm_num : 2 ≤ 7)))
    have : a * e ≤ w685934 M 1 := by
      rw [w442955, w583291]; exact w053487 ha he
    rw [w442955]; exact w942801 this ((by omega : 1 ≤ M).trans (w492244 M 1))
  have hnum : w312816 M 11 (w199404 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a') :=
    ((((w312816.X hM _).pow (by rw [w583291]; exact ha')).mono (by norm_num)).mul
      (w727808 hM hd₀ hd' hga true)).mul
      (((w238427 hM hd₀ hd').pow hneg).mono (by norm_num))
  have hden : w312816 M 11 (w035197 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a') :=
    ((((w312816.X hM _).pow (by rw [w583291]; exact ha')).mono (by norm_num)).mul
      (w727808 hM hd₀ hd' hga false)).mul
      (((w238427 hM hd₀ hd').pow hpos).mono (by norm_num))
  fin_cases i
  · exact (((w312816.X hM _).mono (k' := 14) (by norm_num)).mul (w140727 hden hnum)).v121055
      (((w312816.X hM _).mono (k' := 14) (by norm_num)).mul (w140727 hnum hden))
  · exact (((w312816.X hM _).mono (k' := 1) (by norm_num)).v121055
      ((w312816.X hM _).mul (w312816.X hM _))).mono (by norm_num)
  · exact ((((w312816.X hM _).mul (w312816.X hM _)).add ((w312816.X hM _).mul (w312816.X hM _))).v121055
      (w312816.v122109 hM)).mono (by norm_num)

private theorem w078919 (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (hd' : d' ≤ M) (a₀ : 𝒞.θ) (α : 𝒞.A)
    (hΔ : w312816 M 4 (𝒞.Δ α)) :
    w312816 M 17 (w641284 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α) := by
  have hX : w312816 M 2 (X (den true) * X (den false) * X w197796 : w433030 𝒞 d₀ d') :=
    ((w312816.X hM _).mul (w312816.X hM _)).mul ((w312816.X hM _).mono (by norm_num))
  have w728137 : w312816 M 13 (∏ c : Bool,
      w146543 (w880696 (w026991 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) d'
        (Polynomial.derivative (w026991 c))) *
      w146543 (w880696 (w026991 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) d'
        ((Polynomial.derivative (w335294 c)).comp (w114471 c))) *
      w146543 (w880696 (w026991 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) d' (w132028 c))) := by
    refine w312816.v227210 _ _ ?_ fun c _ => ?_
    · rw [Finset.card_univ, Fintype.card_bool]; exact (by omega : 2 ≤ M).trans (w492244 M 12)
    · exact (((w812572 (w407520 hM hd' (by norm_num) c
          (w657625 hM hd' c).v367928)).mono (by norm_num)).mul
        (w812572 (w407520 hM hd' (by norm_num) c
          ((w613115 hM hd₀ c).v367928.comp
            ((w770288 hM hd' _).mono (k' := 3) (by norm_num)))))).mul
        ((w812572 (w407520 hM hd' (by norm_num) c
          ((w770288 hM hd' _).mono (k' := 2) (by norm_num)))).mono (by norm_num))
  exact ((((hX.mono (by norm_num)).mul w728137).mul
    ((w812572 (w407520 hM hd' (by norm_num) true
      (w365936 hM hd₀ hd' true (Sum.inl a₀)))).mono (by norm_num))).mul
    ((w812572 (w407520 hM hd' (by norm_num) true
      (w326528.aeval hΔ (w365936 hM hd₀ hd' true)))).mono (by norm_num))).mul
    ((w812572 (w238427 hM hd₀ hd')).mono (by norm_num))

end w161533

section Final

variable {𝒞 : Cone} {d₀ d' M : ℕ}

private theorem w303010 (hM : 2 ≤ M) : 16 ≤ w685934 M 1 := by
  rw [w442955, w583291]
  calc 16 ≤ (M + 2) ^ 2 := by nlinarith
    _ ≤ w579509 M := w082152   (by omega)

private theorem w813321 (hM : 2 ≤ M) {x : ℕ} (hx : x ≤ 16 * (M * M)) :
    x ≤ w685934 M 2 := by
  refine hx.trans ?_
  rw [w442955]
  exact w053487 (w303010 hM)
    (by rw [w442955, w583291]; exact w053487 le_rfl le_rfl)

private theorem w742027 (hM : 2 ≤ M) (hd₀ : d₀ ≤ M) (hd' : d' ≤ M)
    (hθ : Fintype.card 𝒞.θ ≤ M) (hη : Fintype.card 𝒞.η ≤ M) (hΦ : Fintype.card 𝒞.Φ ≤ M) :
    Fintype.card (w121505 𝒞 d₀ d') ≤ w685934 M 2 := by
  refine w813321 hM ?_
  simp only [w121505, w804793, w697648, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_bool, Fintype.card_unit, Fintype.card_fin]
  nlinarith [Nat.mul_le_mul hθ hd₀, Nat.mul_le_mul hη hd', Nat.mul_le_mul hΦ hd']

private theorem w012467 (hM : 2 ≤ M) (hd' : d' ≤ M)
    (hθ : Fintype.card 𝒞.θ ≤ M) (hη : Fintype.card 𝒞.η ≤ M)
    {w083519 : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ)} (w783857 : w083519.card ≤ M) :
    Fintype.card (w999851 𝒞 d' w083519) ≤ w685934 M 2 := by
  refine w813321 hM ?_
  simp only [w999851, w115266, w156223, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_coe]
  nlinarith [Nat.mul_le_mul w783857 hd', Nat.mul_le_mul hθ hd', Nat.mul_le_mul hη hd']

def w729953 (N a a' : ℕ) : ℕ := w685934 (N + a + a' + 2) 20

private theorem w962365 :
    Computable (fun x : ℕ × ℕ × ℕ => w729953 x.1 x.2.1 x.2.2) :=
  ((w929426 20).comp (Primrec.nat_add.comp (Primrec.nat_add.comp
    (Primrec.nat_add.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)) (Primrec.const 2))).to_comp

theorem w689583 : w134858 w729953 := by
  intro 𝒞 N d₀ d' g e a a' a₀ α w083519 w783857 w480907 hθ hη hΦ hk₁ hwt hW w760243 w072802 hd₀ hd' hg he
  set M := N + a + a' + 2 with w357003
  have hM : 2 ≤ M := by omega
  have hN : N ≤ M := by omega
  have hτ : Fintype.card (𝒞.θ ⊕ 𝒞.η) ≤ 2 * M := by rw [Fintype.card_sum]; omega
  have w133185 : ∀ G ∈ w083519, w312816 M 4 G := fun G hG =>
    (w951543 hM hN hτ (w480907 G hG).1 (w480907 G hG).2).mono (by norm_num)
  have hW' : ∀ f, w312816 M 4 (𝒞.W f) := fun f =>
    (w951543 hM hN hτ (hW f).1 (hW f).2).mono (by norm_num)
  have hΔ : w312816 M 4 (𝒞.Δ α) := (w951543 hM hN hτ w760243 w072802).mono (by norm_num)
  have w122475 : ∀ v, 𝒞.v668546 v ≤ M := by
    intro v; rcases v with _ | y
    · change 1 ≤ M; omega
    · exact (hwt y).trans hN
  have hU := (w078919 (d₀ := d₀) (d' := d') hM (hd₀.trans hN) (hd'.trans hN) a₀ α hΔ).mono
    (k' := 20) (by norm_num)
  refine ⟨⟨(w742027 hM (hd₀.trans hN) (hd'.trans hN) (hθ.trans hN) (hη.trans hN)
    (hΦ.trans hN)).trans (w546558 M (by norm_num)),
    (w012467 hM (hd'.trans hN) (hθ.trans hN) (hη.trans hN)
      (w783857.trans hN)).trans (w546558 M (by norm_num)), fun j => ?_⟩,
    hU.w483221.1, hU.w483221.2⟩
  rcases j with ⟨c, i⟩ | i | i
  · exact ((w812572 (w665530 hM (hd₀.trans hN) (hd'.trans hN) (hg.trans hN)
      (hΦ.trans hN) w133185 hW' c i)).mono (by norm_num)).w483221
  · exact ((w812572 (w691130 hM (hd₀.trans hN) (hd'.trans hN) w122475 i)).mono
      (by norm_num)).w483221
  · exact ((w522967 hM (hd₀.trans hN) (hd'.trans hN) (hg.trans hN) (he.trans hN)
      (by omega) (by omega) (hk₁.trans hN) i).mono (by norm_num)).w483221

end Final

theorem w325941 : w025147 :=
  ⟨w729953, w962365, w689583⟩

end w439130.w611278
