import Mathlib
import R.M70167

namespace w947660

def w129238 (m : ℕ) (c : ℕ → ℕ) : ℕ := ∑ j ∈ Finset.range m, (m - j) * c j

theorem w831826 (m : ℕ) (c : ℕ → ℕ) :
    w129238 m c = ∑ j ∈ Finset.range m, (m - j) * c j := rfl

theorem w007259 (m : ℕ) (c d : ℕ → ℕ) :
    w129238 m (fun j => c j + d j) = w129238 m c + w129238 m d := by
  simp [w129238, Nat.mul_add, Finset.sum_add_distrib]

theorem w096314 (m : ℕ) (c d : ℕ → ℕ) :
    w129238 m (c + d) = w129238 m c + w129238 m d :=
  w007259 m c d

theorem w117065 (m n : ℕ) (c : ℕ → ℕ) :
    w129238 m (fun j => n * c j) = n * w129238 m c := by
  simp [w129238, Finset.mul_sum, Nat.mul_left_comm]

theorem w318661 (m n : ℕ) (c : ℕ → ℕ) :
    w129238 m (n • c) = n * w129238 m c := by
  have : (n • c) = fun j => n * c j := by
    funext j
    simp [Pi.smul_apply, smul_eq_mul]
  rw [this, w117065]

theorem w026335 (m i : ℕ) (hi : i ∈ Finset.range m) :
    w129238 m (Pi.single i 1) = m - i := by
  rw [w831826, Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · intro hni
    exact absurd hi hni

theorem w602139 {M : Type*} [CommMonoid M] (f : ℕ → M) (m : ℕ) :
    (List.map f (List.range m)).prod = ∏ j ∈ Finset.range m, f j := by
  induction m with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.prod_append, ih, Finset.prod_range_succ]
      simp

section w984535

variable (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]

def w972769 (J : Ideal S) (m : ℕ) (c : ℕ → ℕ) : Ideal S :=
  ∏ j ∈ Finset.range m, w307510 k j J ^ c j

theorem w503428 (J : Ideal S) (m : ℕ) (c : ℕ → ℕ) :
    w972769 k J m c = ∏ j ∈ Finset.range m, w307510 k j J ^ c j := rfl

theorem w065487 (J : Ideal S) (m : ℕ) :
    w972769 k J m (fun _ => 0) = ⊤ := by
  simp [w503428, Ideal.one_eq_top]

theorem w333343 (J : Ideal S) (m : ℕ) (c d : ℕ → ℕ) :
    w972769 k J m c * w972769 k J m d = w972769 k J m (fun j => c j + d j) := by
  rw [w503428, w503428, w503428, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => (pow_add _ _ _).symm

theorem w693881 (J : Ideal S) (m : ℕ) (c d : ℕ → ℕ) :
    w972769 k J m c * w972769 k J m d = w972769 k J m (c + d) :=
  w333343 k J m c d

private theorem w755186 (J : Ideal S) (m n : ℕ) (c : ℕ → ℕ) :
    (∏ j ∈ Finset.range m, w307510 k j J ^ c j) ^ n
      = ∏ j ∈ Finset.range m, w307510 k j J ^ (n * c j) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.prod_range_succ, mul_pow, ih, Finset.prod_range_succ, ← pow_mul,
        Nat.mul_comm (c m) n]

theorem w918512 (J : Ideal S) (m n : ℕ) (c : ℕ → ℕ) :
    w972769 k J m c ^ n = w972769 k J m (fun j => n * c j) := by
  rw [w503428, w503428]
  exact w755186 k J m n c

theorem w735174 (J : Ideal S) (m n : ℕ) (c : ℕ → ℕ) :
    w972769 k J m c ^ n = w972769 k J m (n • c) := by
  have h : (n • c) = fun j => n * c j := by
    funext j
    simp [Pi.smul_apply, smul_eq_mul]
  rw [h, w918512]

theorem w207243 (J : Ideal S) (m i : ℕ) (hi : i ∈ Finset.range m) :
    w972769 k J m (Pi.single i 1) = w307510 k i J := by
  rw [w503428, Finset.prod_eq_single i]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · intro hni
    exact absurd hi hni

def w029786 (J : Ideal S) (m s : ℕ) : Ideal S :=
  ⨆ c : ℕ → ℕ, ⨆ _ : s ≤ w129238 m c, w972769 k J m c

theorem w394966 (J : Ideal S) (m s : ℕ) :
    w029786 k J m s = ⨆ c : ℕ → ℕ, ⨆ _ : s ≤ w129238 m c, w972769 k J m c := rfl

theorem w234303 (J : Ideal S) (m s : ℕ) (c : ℕ → ℕ)
    (hc : s ≤ w129238 m c) : w972769 k J m c ≤ w029786 k J m s :=
  le_iSup_of_le c (le_iSup_of_le hc le_rfl)

theorem w566061 (J : Ideal S) (m s : ℕ) (K : Ideal S) :
    w029786 k J m s ≤ K ↔ ∀ c : ℕ → ℕ, s ≤ w129238 m c → w972769 k J m c ≤ K := by
  constructor
  · intro h c hc
    exact le_trans (w234303 k J m s c hc) h
  · intro h
    exact iSup_le fun c => iSup_le fun hc => h c hc

theorem w714373 (J : Ideal S) (m : ℕ) : w029786 k J m 0 = ⊤ := by
  refine eq_top_iff.mpr ?_
  rw [← w065487 k J m]
  exact w234303 k J m 0 (fun _ => 0) (Nat.zero_le _)

theorem w365447 (J : Ideal S) (m : ℕ) {s t : ℕ} (h : s ≤ t) :
    w029786 k J m t ≤ w029786 k J m s := by
  rw [w566061]
  intro c hc
  exact w234303 k J m s c (le_trans h hc)

theorem w580601 (J : Ideal S) (m s t : ℕ) :
    w029786 k J m s * w029786 k J m t ≤ w029786 k J m (s + t) := by
  rw [w394966, w394966, Submodule.iSup_mul]
  refine iSup_le fun c => ?_
  rw [Submodule.iSup_mul]
  refine iSup_le fun hc => ?_
  rw [Submodule.mul_iSup]
  refine iSup_le fun d => ?_
  rw [Submodule.mul_iSup]
  refine iSup_le fun hd => ?_
  rw [w333343]
  refine w234303 k J m _ _ ?_
  rw [w007259]
  exact Nat.add_le_add hc hd

private theorem w087198 {R : Type*} [CommRing R] (B X Y T : Ideal R)
    (hX : B * X ≤ T) (hY : B * Y ≤ T) : B * (X ⊔ Y) ≤ T := by
  refine Ideal.mul_le.mpr ?_
  intro b hb z hz
  rcases Submodule.mem_sup.mp hz with ⟨x, hx, y, hy, rfl⟩
  rw [mul_add]
  exact Submodule.add_mem T (hX (Ideal.mul_mem_mul hb hx)) (hY (Ideal.mul_mem_mul hb hy))

private theorem w162783 {A : Type*} [CommRing A] {R : Type*} [CommRing R]
    [Algebra A R] : w516337 A (1 : Ideal R) = 1 := by
  rw [Ideal.one_eq_top]
  exact w744228 A

private theorem w177964 (m i : ℕ) (hi : i < m) (c d : ℕ → ℕ)
    (w713276 : ∀ j, j ≠ i → d j = c j) (hdi : d i + 1 = c i) :
    w129238 m c = w129238 m d + (m - i) := by
  have hmem : i ∈ Finset.range m := Finset.mem_range.mpr hi
  have w883471 : w129238 m c
      = (m - i) * c i + ∑ j ∈ (Finset.range m).erase i, (m - j) * c j := by
    rw [w831826]
    exact (Finset.add_sum_erase (Finset.range m) (fun j => (m - j) * c j) hmem).symm
  have w817435 : w129238 m d
      = (m - i) * d i + ∑ j ∈ (Finset.range m).erase i, (m - j) * d j := by
    rw [w831826]
    exact (Finset.add_sum_erase (Finset.range m) (fun j => (m - j) * d j) hmem).symm
  have h3 : ∑ j ∈ (Finset.range m).erase i, (m - j) * d j
      = ∑ j ∈ (Finset.range m).erase i, (m - j) * c j :=
    Finset.sum_congr rfl fun j hj => by rw [w713276 j (Finset.ne_of_mem_erase hj)]
  rw [w883471, w817435, h3, ← hdi]
  ring

private theorem w239641 {A : Type*} [CommRing A] {R : Type*} [CommRing R]
    [Algebra A R] (J : Ideal R) (m i : ℕ) (hi : i < m) (c d : ℕ → ℕ)
    (w713276 : ∀ j, j ≠ i → d j = c j) (hdi : d i = c i + 1) :
    w972769 A J m d = w307510 A i J * w972769 A J m c := by
  have hmem : i ∈ Finset.range m := Finset.mem_range.mpr hi
  have w817435 : w972769 A J m d
      = w307510 A i J ^ d i *
        ∏ j ∈ (Finset.range m).erase i, w307510 A j J ^ d j := by
    rw [w503428]
    exact (Finset.mul_prod_erase (Finset.range m) (fun j => w307510 A j J ^ d j) hmem).symm
  have w883471 : w972769 A J m c
      = w307510 A i J ^ c i *
        ∏ j ∈ (Finset.range m).erase i, w307510 A j J ^ c j := by
    rw [w503428]
    exact (Finset.mul_prod_erase (Finset.range m) (fun j => w307510 A j J ^ c j) hmem).symm
  have h3 : ∏ j ∈ (Finset.range m).erase i, w307510 A j J ^ d j
      = ∏ j ∈ (Finset.range m).erase i, w307510 A j J ^ c j :=
    Finset.prod_congr rfl fun j hj => by rw [w713276 j (Finset.ne_of_mem_erase hj)]
  rw [w817435, w883471, h3, hdi, pow_succ]
  simp only [mul_comm, mul_assoc]

private theorem w151714 {A : Type*} [CommRing A] {R : Type*}
    [CommRing R] [Algebra A R] (J : Ideal R) (m s i : ℕ) (hi : i < m) (c d : ℕ → ℕ)
    (w713276 : ∀ j, j ≠ i → d j = c j) (hdi : d i + 1 = c i) (hc : s + 1 ≤ w129238 m c) :
    w307510 A (i + 1) J * w972769 A J m d ≤ w029786 A J m s := by
  have hw : w129238 m c = w129238 m d + (m - i) :=
    w177964 m i hi c d w713276 hdi
  rcases Nat.lt_or_ge (i + 1) m with hlt | w112245
  · have hmono : w972769 A J m (fun j => if j = i + 1 then d j + 1 else d j)
        = w307510 A (i + 1) J * w972769 A J m d :=
      w239641 J m (i + 1) hlt d (fun j => if j = i + 1 then d j + 1 else d j)
        (fun j hj => by simp [hj]) (by simp)
    have hw' : w129238 m (fun j => if j = i + 1 then d j + 1 else d j)
        = w129238 m d + (m - (i + 1)) :=
      w177964 m (i + 1) hlt (fun j => if j = i + 1 then d j + 1 else d j) d
        (fun j hj => by simp [hj]) (by simp)
    refine le_trans (le_of_eq hmono.symm)
      (w234303 A J m s (fun j => if j = i + 1 then d j + 1 else d j) ?_)
    omega
  · have hle : w307510 A (i + 1) J * w972769 A J m d ≤ w972769 A J m d :=
      Ideal.mul_le.mpr fun r _ t ht => Ideal.mul_mem_left _ r ht
    refine le_trans hle (w234303 A J m s d ?_)
    omega

private theorem w057549 {A : Type*} [CommRing A] {R : Type*} [CommRing R]
    [Algebra A R] (J T : Ideal R) (c : ℕ → ℕ) :
    ∀ (n : ℕ) (B : Ideal R),
      B * (∏ j ∈ Finset.range n, w307510 A j J ^ c j) ≤ T →
      (∀ i, i < n → ∀ d : ℕ → ℕ, (∀ j, j ≠ i → d j = c j) → d i + 1 = c i →
        B * (w307510 A (i + 1) J *
          ∏ j ∈ Finset.range n, w307510 A j J ^ d j) ≤ T) →
      B * w516337 A (∏ j ∈ Finset.range n, w307510 A j J ^ c j) ≤ T := by
  intro n
  induction n with
  | zero =>
      intro B h1 _
      rw [Finset.range_zero, Finset.prod_empty, w162783, mul_one]
      rw [Finset.range_zero, Finset.prod_empty, mul_one] at h1
      exact h1
  | succ n ih =>
      intro B h1 h2
      rw [Finset.prod_range_succ] at h1
      rw [Finset.prod_range_succ]
      refine le_trans (Ideal.mul_mono le_rfl (w901210 A _ _)) ?_
      refine w087198 B _ _ T ?_ ?_
      · rcases Nat.eq_zero_or_pos (c n) with h0 | hpos
        · rw [h0, pow_zero, mul_one] at h1
          rw [h0, pow_zero, w162783, mul_one]
          exact h1
        · obtain ⟨e, he⟩ : ∃ e, c n = e + 1 := ⟨c n - 1, by omega⟩
          have w094685 : (∏ j ∈ Finset.range n, w307510 A j J ^ (if j = n then e else c j))
              = ∏ j ∈ Finset.range n, w307510 A j J ^ c j :=
            Finset.prod_congr rfl fun j hj => by
              rw [if_neg (Nat.ne_of_lt (Finset.mem_range.mp hj))]
          have w423175 : w307510 A n J ^ (if n = n then e else c n)
              = w307510 A n J ^ e := by simp
          have w728137 : (∏ j ∈ Finset.range (n + 1),
                w307510 A j J ^ (if j = n then e else c j))
              = (∏ j ∈ Finset.range n, w307510 A j J ^ c j) *
                w307510 A n J ^ e := by
            rw [Finset.prod_range_succ, w094685, w423175]
          have hd : B * (w307510 A (n + 1) J *
              ((∏ j ∈ Finset.range n, w307510 A j J ^ c j) *
                w307510 A n J ^ e)) ≤ T := by
            rw [← w728137]
            exact h2 n (Nat.lt_succ_self n) (fun j => if j = n then e else c j)
              (fun j hj => by simp [hj]) (by simp [he])
          have w424931 : w516337 A (w307510 A n J ^ c n)
              ≤ w307510 A n J ^ e * w307510 A (n + 1) J := by
            rw [he, w280806]
            exact w690889 A (w307510 A n J) e
          refine le_trans (Ideal.mul_mono le_rfl (Ideal.mul_mono le_rfl w424931)) ?_
          refine le_trans (le_of_eq ?_) hd
          simp only [mul_comm, mul_left_comm, mul_assoc]
      · have heq : B * (w307510 A n J ^ c n *
            w516337 A (∏ j ∈ Finset.range n, w307510 A j J ^ c j))
            = (B * w307510 A n J ^ c n) *
              w516337 A (∏ j ∈ Finset.range n, w307510 A j J ^ c j) :=
          (mul_assoc _ _ _).symm
        rw [heq]
        refine ih (B * w307510 A n J ^ c n) ?_ ?_
        · refine le_trans (le_of_eq ?_) h1
          simp only [mul_comm, mul_assoc]
        · intro i hi d w713276 hdi
          have hd := h2 i (Nat.lt_succ_of_lt hi) d w713276 hdi
          rw [Finset.prod_range_succ, w713276 n (by omega : n ≠ i)] at hd
          refine le_trans (le_of_eq ?_) hd
          simp only [mul_comm, mul_left_comm, mul_assoc]

theorem w075258 (J : Ideal S) (m s : ℕ) :
    w516337 k (w029786 k J m (s + 1)) ≤ w029786 k J m s := by
  rw [w394966 k J m (s + 1)]
  refine (w804062 k _).trans (iSup_le ?_)
  intro c
  refine (w804062 k _).trans (iSup_le ?_)
  intro hc
  rw [w503428]
  refine le_trans (le_of_eq (one_mul _).symm) ?_
  refine w057549 J (w029786 k J m s) c m 1 ?_ ?_
  · rw [one_mul]
    exact w234303 k J m s c (by omega)
  · intro i hi d w713276 hdi
    rw [one_mul]
    exact w151714 J m s i hi c d w713276 hdi hc

theorem w939964 (J : Ideal S) (m s j : ℕ) :
    w307510 k j (w029786 k J m s) ≤ w029786 k J m (s - j) := by
  induction j with
  | zero =>
      simp only [w677239, Nat.sub_zero]
      exact le_rfl
  | succ j ih =>
      rw [w280806]
      refine le_trans (w458067 k ih) ?_
      rcases Nat.eq_zero_or_pos (s - j) with h | h
      · have hsj : s - (j + 1) = 0 := by omega
        rw [hsj, w714373]
        exact le_top
      · obtain ⟨t, ht⟩ : ∃ t, s - j = t + 1 := ⟨s - j - 1, by omega⟩
        have hsj : s - (j + 1) = t := by omega
        rw [ht, hsj]
        exact w075258 k J m t

theorem w810121 (J : Ideal S) (m s : ℕ) (hs : 1 ≤ s) :
    w307510 k (s - 1) (w029786 k J m s) * w516337 k (w029786 k J m s) ≤
      w029786 k J m s := by
  have hss : s - (s - 1) = 1 := by omega
  have hsum : 1 + (s - 1) = s := by omega
  have h1 : w307510 k (s - 1) (w029786 k J m s) ≤ w029786 k J m 1 := by
    have h := w939964 k J m s (s - 1)
    rwa [hss] at h
  have h2 : w516337 k (w029786 k J m s) ≤ w029786 k J m (s - 1) := by
    have h := w939964 k J m s 1
    rwa [w855767] at h
  refine le_trans (Ideal.mul_mono h1 h2) ?_
  have h3 := w580601 k J m 1 (s - 1)
  rwa [hsum] at h3

private theorem w431977 {m : ℕ} {c : ℕ → ℕ}
    (hc : 1 ≤ w129238 m c) : ∃ j ∈ Finset.range m, c j ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hz : w129238 m c = 0 := by
    rw [w831826]
    exact Finset.sum_eq_zero fun j hj => by rw [hcon j hj, Nat.mul_zero]
  rw [hz] at hc
  exact Nat.not_succ_le_zero 0 hc

theorem w699771 (J : Ideal S) (m : ℕ) (_hm : 1 ≤ m) :
    w029786 k J m 1 ≤ w307510 k (m - 1) J := by
  rw [w566061]
  intro c hc
  obtain ⟨j, hj, hcj⟩ := w431977 hc
  have hjm : j ≤ m - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)
  refine le_trans ?_ (w830227 k hjm J)
  have hsplit : w307510 k j J ^ c j *
      ∏ x ∈ (Finset.range m).erase j, w307510 k x J ^ c x =
      ∏ x ∈ Finset.range m, w307510 k x J ^ c x :=
    Finset.mul_prod_erase (Finset.range m) (fun x => w307510 k x J ^ c x) hj
  rw [w503428, ← hsplit]
  exact le_trans Ideal.mul_le_left (Ideal.pow_le_self hcj)

theorem w023388 (I J : Ideal S) (m s : ℕ) (K : Ideal S) :
    I * w029786 k J m s ≤ K ↔
      ∀ c : ℕ → ℕ, s ≤ w129238 m c → I * w972769 k J m c ≤ K := by
  constructor
  · intro h c hc
    exact le_trans (Ideal.mul_mono le_rfl (w234303 k J m s c hc)) h
  · intro h
    rw [w394966, Submodule.mul_iSup]
    refine iSup_le fun c => ?_
    rw [Submodule.mul_iSup]
    exact iSup_le fun hc => h c hc

theorem w357958 (J : Ideal S) (m : ℕ) (hm : 1 ≤ m) {x : S}
    (hx : x ∈ w307510 k (m - 1) J) (n : ℕ) (c : ℕ → ℕ) :
    Ideal.span {x ^ n} * w972769 k J m c ≤ w029786 k J m (w129238 m c + n) := by
  have hmem : (m - 1) ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  have w477261 : Ideal.span {x ^ n} ≤ w972769 k J m (n • Pi.single (m - 1) 1) := by
    rw [← w735174, w207243 k J m (m - 1) hmem,
      Ideal.span_singleton_le_iff_mem]
    exact Ideal.pow_mem_pow hx n
  refine le_trans (Ideal.mul_mono w477261 le_rfl) ?_
  rw [w693881]
  refine w234303 k J m _ _ ?_
  rw [w096314, w318661, w026335 m (m - 1) hmem]
  have hmm : m - (m - 1) = 1 := by omega
  rw [hmm]
  omega

theorem w676002 (J : Ideal S) (m : ℕ) (hm : 1 ≤ m) {x : S}
    (hx : x ∈ w307510 k (m - 1) J) (n t : ℕ) :
    Ideal.span {x ^ n} * w029786 k J m t ≤ w029786 k J m (t + n) := by
  rw [w023388]
  intro c hc
  refine le_trans (w357958 k J m hm hx n c) ?_
  exact w365447 k J m (Nat.add_le_add_right hc n)

private theorem w426767 (J : Ideal S) (m i : ℕ) :
    w307510 k i J ≤ w029786 k J m (m - i) := by
  rcases Nat.lt_or_ge i m with h | h
  · have hi : i ∈ Finset.range m := Finset.mem_range.mpr h
    have hle := w234303 k J m (m - i) (Pi.single i 1)
      (w026335 m i hi).ge
    rwa [w207243 k J m i hi] at hle
  · have hmi : m - i = 0 := by omega
    rw [hmi, w714373]
    exact le_top

private theorem w240667 (J : Ideal S) (m : ℕ) (c : ℕ → ℕ)
    (w579418 : ∀ j ∈ Finset.range m, c j = 0) :
    w516337 k (w972769 k J m c) ≤ w029786 k J m (w129238 m c - 1) := by
  have hw : w129238 m c = 0 := by
    rw [w831826]
    exact Finset.sum_eq_zero fun j hj => by simp [w579418 j hj]
  have w254759 : w129238 m c - 1 = 0 := by omega
  rw [w254759, w714373]
  exact le_top

private theorem w843866 (J : Ideal S) (m i n : ℕ) (c : ℕ → ℕ)
    (hi : i ∈ Finset.range m) (hn : c i = n + 1) :
    w972769 k J m c
      = w307510 k i J * w972769 k J m (fun j => if j = i then n else c j) := by
  have w453431 : w307510 k i J ^ c i
      * ∏ x ∈ (Finset.range m).erase i, w307510 k x J ^ c x
      = ∏ x ∈ Finset.range m, w307510 k x J ^ c x :=
    Finset.mul_prod_erase (Finset.range m) (fun x => w307510 k x J ^ c x) hi
  have w060296 : w307510 k i J ^ (if i = i then n else c i)
      * ∏ x ∈ (Finset.range m).erase i, w307510 k x J ^ (if x = i then n else c x)
      = ∏ x ∈ Finset.range m, w307510 k x J ^ (if x = i then n else c x) :=
    Finset.mul_prod_erase (Finset.range m)
      (fun x => w307510 k x J ^ (if x = i then n else c x)) hi
  have w963259 : ∏ x ∈ (Finset.range m).erase i,
        w307510 k x J ^ (if x = i then n else c x)
      = ∏ x ∈ (Finset.range m).erase i, w307510 k x J ^ c x :=
    Finset.prod_congr rfl fun x hx => by simp [Finset.ne_of_mem_erase hx]
  have hif : (if i = i then n else c i) = n := by simp
  rw [w503428, w503428, ← w453431, ← w060296, w963259, hif, hn, pow_succ,
    mul_assoc, mul_left_comm]

private theorem w654935 (m i n : ℕ) (c : ℕ → ℕ) (hi : i ∈ Finset.range m)
    (hn : c i = n + 1) :
    w129238 m c = (m - i) + w129238 m (fun j => if j = i then n else c j) := by
  have w453431 : (m - i) * c i + ∑ x ∈ (Finset.range m).erase i, (m - x) * c x
      = ∑ x ∈ Finset.range m, (m - x) * c x :=
    Finset.add_sum_erase (Finset.range m) (fun x => (m - x) * c x) hi
  have w060296 : (m - i) * (if i = i then n else c i)
      + ∑ x ∈ (Finset.range m).erase i, (m - x) * (if x = i then n else c x)
      = ∑ x ∈ Finset.range m, (m - x) * (if x = i then n else c x) :=
    Finset.add_sum_erase (Finset.range m)
      (fun x => (m - x) * (if x = i then n else c x)) hi
  have w963259 : ∑ x ∈ (Finset.range m).erase i, (m - x) * (if x = i then n else c x)
      = ∑ x ∈ (Finset.range m).erase i, (m - x) * c x :=
    Finset.sum_congr rfl fun x hx => by simp [Finset.ne_of_mem_erase hx]
  have hif : (if i = i then n else c i) = n := by simp
  rw [w831826, w831826, ← w453431, ← w060296, w963259, hif, hn]
  generalize m - i = a
  ring

private theorem w783045 (m i n : ℕ) (c : ℕ → ℕ) (hi : i ∈ Finset.range m)
    (hn : c i = n + 1) :
    ∑ j ∈ Finset.range m, c j
      = (∑ j ∈ Finset.range m, (if j = i then n else c j)) + 1 := by
  have w453431 : c i + ∑ x ∈ (Finset.range m).erase i, c x
      = ∑ x ∈ Finset.range m, c x :=
    Finset.add_sum_erase (Finset.range m) (fun x => c x) hi
  have w060296 : (if i = i then n else c i)
      + ∑ x ∈ (Finset.range m).erase i, (if x = i then n else c x)
      = ∑ x ∈ Finset.range m, (if x = i then n else c x) :=
    Finset.add_sum_erase (Finset.range m) (fun x => if x = i then n else c x) hi
  have w963259 : ∑ x ∈ (Finset.range m).erase i, (if x = i then n else c x)
      = ∑ x ∈ (Finset.range m).erase i, c x :=
    Finset.sum_congr rfl fun x hx => by simp [Finset.ne_of_mem_erase hx]
  have hif : (if i = i then n else c i) = n := by simp
  rw [← w453431, ← w060296, w963259, hif, hn]
  exact add_right_comm n 1 _

private theorem w760161 (J : Ideal S) (m i : ℕ) (c d : ℕ → ℕ)
    (hi : i ∈ Finset.range m)
    (hM : w972769 k J m c = w307510 k i J * w972769 k J m d)
    (hW : w129238 m c = (m - i) + w129238 m d)
    (hd : w516337 k (w972769 k J m d) ≤ w029786 k J m (w129238 m d - 1)) :
    w516337 k (w972769 k J m c) ≤ w029786 k J m (w129238 m c - 1) := by
  have w588651 : i < m := Finset.mem_range.mp hi
  rw [hM]
  refine le_trans
    (w901210 k (w307510 k i J) (w972769 k J m d)) ?_
  refine sup_le ?_ ?_
  · refine le_trans (Ideal.mul_mono (w426767 k J m i) hd) ?_
    refine le_trans (w580601 k J m (m - i) (w129238 m d - 1)) ?_
    exact w365447 k J m (by omega)
  · rw [← w280806 k i J]
    refine le_trans (Ideal.mul_mono
      (w234303 k J m (w129238 m d) d le_rfl)
      (w426767 k J m (i + 1))) ?_
    refine le_trans (w580601 k J m (w129238 m d) (m - (i + 1))) ?_
    exact w365447 k J m (by omega)

private theorem w444692 (J : Ideal S) (m N : ℕ) :
    ∀ c : ℕ → ℕ, (∑ j ∈ Finset.range m, c j) ≤ N →
      w516337 k (w972769 k J m c) ≤ w029786 k J m (w129238 m c - 1) := by
  induction N with
  | zero =>
      intro c hc
      refine w240667 k J m c fun j hj => ?_
      exact Nat.le_zero.mp
        (le_trans (Finset.single_le_sum (fun x _ => Nat.zero_le (c x)) hj) hc)
  | succ N ih =>
      intro c hc
      by_cases w579418 : ∀ j ∈ Finset.range m, c j = 0
      · exact w240667 k J m c w579418
      · push Not at w579418
        obtain ⟨i, hi, hci⟩ := w579418
        obtain ⟨n, hn⟩ : ∃ n, c i = n + 1 := ⟨c i - 1, by omega⟩
        have hsub : (∑ j ∈ Finset.range m, (if j = i then n else c j)) ≤ N := by
          have hs := w783045 m i n c hi hn
          omega
        exact w760161 k J m i c (fun j => if j = i then n else c j) hi
          (w843866 k J m i n c hi hn)
          (w654935 m i n c hi hn)
          (ih (fun j => if j = i then n else c j) hsub)

theorem w080201 (J : Ideal S) (m : ℕ) (c : ℕ → ℕ) :
    w516337 k (w972769 k J m c) ≤ w029786 k J m (w129238 m c - 1) := by
  exact w444692 k J m (∑ j ∈ Finset.range m, c j) c le_rfl

section CharZero

variable [Algebra ℚ S]

private theorem w777921 {A : Type*} [CommRing A] [Algebra ℚ A] (n : ℕ)
    (I : Ideal A) (y : A) (h : ((n : A) + 1) * y ∈ I) : y ∈ I := by
  have hpos : (0 : ℚ) < (n : ℚ) + 1 := by positivity
  have hq : ((n : ℚ) + 1) ≠ 0 := hpos.ne'
  have w428092 : algebraMap ℚ A ((n : ℚ) + 1) = (n : A) + 1 := by
    rw [map_add, map_one, map_natCast]
  have h1 : algebraMap ℚ A ((n : ℚ) + 1)⁻¹ * (((n : A) + 1) * y) ∈ I :=
    Ideal.mul_mem_left I _ h
  rw [← w428092, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hq, map_one, one_mul] at h1
  exact h1

private theorem w748396 (R : Type*) [CommRing R] {A : Type*} [CommRing A]
    [Algebra R A] (J : Ideal A) (m : ℕ) (hm : 1 ≤ m) {x : A}
    (hx : x ∈ w307510 R (m - 1) J) (s n p : ℕ) {g : A}
    (hg : g ∈ w307510 R n (w029786 R J m s)) :
    x ^ p * g ∈ w029786 R J m ((s - n) + p) := by
  have hg' : g ∈ w029786 R J m (s - n) := w939964 R J m s n hg
  exact w676002 R J m hm hx p (s - n)
    (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self (x ^ p)) hg')

private theorem w695429 (R : Type*) [CommRing R] {A : Type*}
    [CommRing A] [Algebra R A] [Algebra ℚ A] (J : Ideal A) (m : ℕ) (hm : 1 ≤ m) {x : A}
    (hx : x ∈ w307510 R (m - 1) J) (δ : Derivation R A A) (hδ : δ x = 1) (s : ℕ) :
    ∀ d n : ℕ, s + 1 ≤ n + d → ∀ g : A, g ∈ w307510 R n (w029786 R J m s) →
      x ^ n * g ∈ w516337 R (w029786 R J m (s + 1)) := by
  intro d
  induction d with
  | zero =>
      intro n hn g hg
      have h1 : x ^ n * g ∈ w029786 R J m ((s - n) + n) :=
        w748396 R J m hm hx s n n hg
      have h2 : s + 1 ≤ (s - n) + n := by omega
      exact w359464 R _ (w365447 R J m h2 h1)
  | succ d ih =>
      intro n hn g hg
      have h1 : x ^ (n + 1) * g ∈ w029786 R J m ((s - n) + (n + 1)) :=
        w748396 R J m hm hx s n (n + 1) hg
      have h2 : s + 1 ≤ (s - n) + (n + 1) := by omega
      have h3 : x ^ (n + 1) * g ∈ w029786 R J m (s + 1) :=
        w365447 R J m h2 h1
      have h4 : δ (x ^ (n + 1) * g) ∈ w516337 R (w029786 R J m (s + 1)) :=
        w441353 R (w029786 R J m (s + 1)) δ h3
      have h5 : δ g ∈ w307510 R (n + 1) (w029786 R J m s) := by
        rw [w280806]
        exact w441353 R (w307510 R n (w029786 R J m s)) δ hg
      have w911673 : x ^ (n + 1) * δ g ∈ w516337 R (w029786 R J m (s + 1)) :=
        ih (n + 1) (by omega) (δ g) h5
      have w110546 : δ (x ^ (n + 1)) = ((n : A) + 1) * x ^ n := by
        have w462571 := δ.leibniz_pow x (n + 1)
        rw [hδ] at w462571
        simpa using w462571
      have w036682 : ((n : A) + 1) * (x ^ n * g)
          = δ (x ^ (n + 1) * g) - x ^ (n + 1) * δ g := by
        rw [Derivation.leibniz, w110546]
        simp only [smul_eq_mul]
        ring
      refine w777921 n (w516337 R (w029786 R J m (s + 1)))
        (x ^ n * g) ?_
      rw [w036682]
      exact Submodule.sub_mem _ h4 w911673

theorem w414003 (J : Ideal S) (m : ℕ) (hm : 1 ≤ m) {x : S}
    (hx : x ∈ w307510 k (m - 1) J) (δ : Derivation k S S) (hδ : δ x = 1) (s : ℕ) :
    w029786 k J m s ≤ w516337 k (w029786 k J m (s + 1)) := by
  intro g hg
  have h := w695429 k J m hm hx δ hδ s (s + 1) 0 (by omega) g
    (by rw [w677239]; exact hg)
  rwa [pow_zero, one_mul] at h

theorem w003768 (J : Ideal S) (m : ℕ) (hm : 1 ≤ m) {x : S}
    (hx : x ∈ w307510 k (m - 1) J) (δ : Derivation k S S) (hδ : δ x = 1) (t j : ℕ) :
    w029786 k J m t ≤ w307510 k j (w029786 k J m (t + j)) := by
  induction j with
  | zero =>
      have h : w307510 k 0 (w029786 k J m (t + 0)) = w029786 k J m t := by
        rw [Nat.add_zero, w677239]
      exact h.ge
  | succ j ih =>
      have h1 : w029786 k J m (t + j) ≤ w516337 k (w029786 k J m (t + j + 1)) :=
        w414003 k J m hm hx δ hδ (t + j)
      have ht : t + (j + 1) = t + j + 1 := (Nat.add_assoc t j 1).symm
      rw [ht, w034189, w855767]
      exact le_trans ih (w627889 k j h1)

theorem w029525 (J : Ideal S) (m : ℕ) (hm : 1 ≤ m) {x : S}
    (hx : x ∈ w307510 k (m - 1) J) (δ : Derivation k S S) (hδ : δ x = 1) (s : ℕ)
    (hs : 1 ≤ s) :
    w307510 k (s - 1) (w029786 k J m s) = w307510 k (m - 1) J := by
  have hmem : (m - 1) ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  refine le_antisymm ?_ ?_
  · have h := w939964 k J m s (s - 1)
    have hss : s - (s - 1) = 1 := by omega
    rw [hss] at h
    exact le_trans h (w699771 k J m hm)
  · have hw : (1 : ℕ) ≤ w129238 m (Pi.single (m - 1) 1) := by
      rw [w026335 m (m - 1) hmem]
      omega
    have h1 := w234303 k J m 1 (Pi.single (m - 1) 1) hw
    rw [w207243 k J m (m - 1) hmem] at h1
    have h2 := w003768 k J m hm hx δ hδ 1 (s - 1)
    have h3 : 1 + (s - 1) = s := by omega
    rw [h3] at h2
    exact le_trans h1 h2

end CharZero

end w984535

end w947660
