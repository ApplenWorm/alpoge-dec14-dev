import P.M72512
import P.M62833
import P.M23272
import P.M12801

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492
open w439130.w966260.v542217 (w007973)
open w439130.V.v748001 (w714333 w130144)

section Truncated
variable {R : Type} [CommRing R]

private structure w165938 (P : R → Prop) : Prop where
  one : P 1
  add : ∀ a b, P a → P b → P (a + b)
  neg : ∀ a, P a → P (-a)
  mul : ∀ a b, P a → P b → P (a * b)

variable {P : R → Prop} {h : R}

private lemma w165938.v665726 (hP : w165938 P) : P 0 := by
  simpa using hP.add 1 (-1) hP.one (hP.neg 1 hP.one)

private lemma w165938.v121055 (hP : w165938 P) {a b : R} (ha : P a) (hb : P b) : P (a - b) := by
  rw [sub_eq_add_neg]
  exact hP.add _ _ ha (hP.neg _ hb)

private lemma w165938.v456241 (hP : w165938 P) (z : ℤ) : P (z : R) := by
  refine Int.induction_on z ?_ ?_ ?_
  · rw [Int.cast_zero]
    exact hP.v665726
  · intro i hi
    rw [Int.cast_add, Int.cast_one]
    exact hP.add _ _ hi hP.one
  · intro i hi
    rw [Int.cast_sub, Int.cast_one]
    exact hP.v121055 hi hP.one

private lemma w165938.pow (hP : w165938 P) {a : R} (ha : P a) : ∀ k : ℕ, P (a ^ k)
  | 0 => by
    rw [pow_zero]
    exact hP.one
  | k + 1 => by
    rw [pow_succ]
    exact hP.mul _ _ (hP.pow ha k) ha

private lemma w165938.w044146 (hP : w165938 P) (hh : P h) (a : ℤ) {q : R} (hq : P q) :
    ∀ k : ℕ, ∃ q', P q' ∧
      (1 + (a : R) * h + h ^ 2 * q) ^ k = 1 + (((k : ℤ) * a : ℤ) : R) * h + h ^ 2 * q'
  | 0 => ⟨0, hP.v665726, by simp⟩
  | k + 1 => by
    obtain ⟨q', hq', e⟩ := hP.w044146 hh a hq k
    have hx : P (1 + (a : R) * h + h ^ 2 * q) :=
      hP.add _ _ (hP.add _ _ hP.one (hP.mul _ _ (hP.v456241 a) hh)) (hP.mul _ _ (hP.pow hh 2) hq)
    refine ⟨q + (((k : ℤ) * a ^ 2 : ℤ) : R) + (((k : ℤ) * a : ℤ) : R) * h * q +
      q' * (1 + (a : R) * h + h ^ 2 * q), ?_, ?_⟩
    · exact hP.add _ _ (hP.add _ _ (hP.add _ _ hq (hP.v456241 _))
        (hP.mul _ _ (hP.mul _ _ (hP.v456241 _) hh) hq)) (hP.mul _ _ hq' hx)
    · rw [pow_succ, e]
      push_cast
      ring

private lemma w165938.w281619 (hP : w165938 P) (hh : P h) :
    ∀ k : ℕ, ∃ g, P g ∧ ∑ i ∈ Finset.range (k + 2), (-h) ^ i = 1 + ((-1 : ℤ) : R) * h + h ^ 2 * g
  | 0 => ⟨0, hP.v665726, by simp [Finset.sum_range_succ]⟩
  | k + 1 => by
    obtain ⟨g, hg, e⟩ := hP.w281619 hh k
    refine ⟨g + (-h) ^ k, hP.add _ _ hg (hP.pow (hP.neg _ hh) k), ?_⟩
    rw [show k + 1 + 2 = (k + 2) + 1 by ring, Finset.sum_range_succ, e]
    ring

private lemma w165938.w711600 (hP : w165938 P) (hh : P h) (e : ℤ) {n : ℕ} (hn : 2 ≤ n) :
    ∃ c, P c ∧ (1 + h) ^ (-e).toNat * (∑ i ∈ Finset.range n, (-h) ^ i) ^ e.toNat =
      1 - (e : R) * h + h ^ 2 * c := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  obtain ⟨g, hg, w659517⟩ := hP.w281619 hh k
  rw [w659517]
  rcases le_or_gt 0 e with he | he
  · rw [Int.toNat_eq_zero.2 (by omega), pow_zero, one_mul]
    obtain ⟨q, hq, eq⟩ := hP.w044146 hh (-1) hg e.toNat
    refine ⟨q, hq, ?_⟩
    rw [eq, show ((e.toNat : ℤ) * -1 : ℤ) = -e by rw [Int.toNat_of_nonneg he]; ring]
    push_cast
    ring
  · rw [Int.toNat_eq_zero.2 he.le, pow_zero, mul_one,
      show (1 + h) = 1 + ((1 : ℤ) : R) * h + h ^ 2 * 0 by push_cast; ring]
    obtain ⟨q, hq, eq⟩ := hP.w044146 hh 1 hP.v665726 (-e).toNat
    refine ⟨q, hq, ?_⟩
    rw [eq, show (((-e).toNat : ℤ) * 1 : ℤ) = -e by rw [Int.toNat_of_nonneg (by omega)]; ring]
    push_cast
    ring

end Truncated

section Graded
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K S κ : Type} [Field K] [CommRing S] [Algebra K S]

private def v897839 (Φ : ℤ → Submodule K S) (ω : (v973332 fun _ : κ => m + 1) → ℤ) (γ : ℤ)
    (a : WittVector p (v129527 S fun _ : κ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈ Φ (Finsupp.weight ω I - p ^ j * (γ - 2 * j))

variable {Φ : ℤ → Submodule K S} {ω : (v973332 fun _ : κ => m + 1) → ℤ} {γ γ' : ℤ}
  {a b : WittVector p (v129527 S fun _ : κ => m + 1)}

private lemma w458345 (γ : ℤ) : v897839 (p := p) Φ ω γ 0 := fun j _ I => by
  simp [WittVector.zero_coeff]

omit [Fact p.Prime] in
private lemma v897839.mono (hΦ : Monotone Φ) (ha : v897839 Φ ω γ a) (h : γ' ≤ γ) :
    v897839 Φ ω γ' a := fun j hj I =>
  hΦ (sub_le_sub_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) _) (ha j hj I)

omit [Fact p.Prime] in
private lemma w995281 {o : κ} {j : ℕ} (hj : j < m + 1) :
    (w317477 p (fun _ : κ => m + 1) S o).coeff j = X (⟨(o, j), hj⟩ : v973332 fun _ : κ => m + 1) := by
  simp only [w317477, WittVector.coeff_mk, hj, ↓reduceDIte]
  rfl

omit [Fact p.Prime] in
private lemma w674806 (w313712 : (1 : S) ∈ Φ 0) (hω : ∀ v, ω v = p ^ v.1.2 * (γ - 2 * v.1.2))
    (o : κ) : v897839 Φ ω γ (w317477 p (fun _ : κ => m + 1) S o) := by
  classical
  intro j hj I
  have hj' : j < m + 1 := Nat.lt_succ_of_le hj
  rw [w995281 hj']
  erw [MvPolynomial.coeff_X]
  split_ifs with hI
  · subst hI
    have hw : ∀ v : v973332 fun _ : κ => m + 1, Finsupp.weight ω (Finsupp.single v 1) = ω v := by
      intro v
      simp [Finsupp.weight_apply]
    erw [hw, hω]
    simpa using w313712
  · exact zero_mem _

private lemma w054283 {s : WittVector p S}
    (hs : ∀ j ≤ m, s.coeff j ∈ Φ (-(p ^ j * (γ - 2 * j)))) :
    v897839 Φ ω γ (WittVector.map (C : S →+* v129527 S fun _ : κ => m + 1) s) := by
  classical
  intro j hj I
  rw [WittVector.map_coeff, MvPolynomial.coeff_C]
  split_ifs with hI
  · subst hI
    simpa using hs j hj
  · exact zero_mem _

private lemma w639980 (hΦ : Monotone Φ) (w313712 : (1 : S) ∈ Φ 0)
    (w081924 : ∀ γ (a b : WittVector p (v129527 S fun _ : κ => m + 1)), v897839 Φ ω γ a → v897839 Φ ω γ b →
      v897839 Φ ω γ (a + b) ∧ v897839 Φ ω γ (-a))
    (hmul : ∀ γ γ' (a b : WittVector p (v129527 S fun _ : κ => m + 1)), v897839 Φ ω γ a →
      v897839 Φ ω γ' b → v897839 Φ ω (γ + γ') (a * b)) :
    w165938 (v897839 (p := p) Φ ω 0) where
  one := by
    have h := w054283 (p := p) (Φ := Φ) (ω := ω) (γ := 0) (s := 1) fun j hj => by
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simpa using w313712
      · rw [WittVector.one_coeff_eq_of_pos _ _ _ hj0]
        exact zero_mem _
    rwa [map_one] at h
  add := fun a b ha hb => (w081924 0 a b ha hb).1
  neg := fun a ha => (w081924 0 a a ha ha).2
  mul := fun a b ha hb => by
    have h := hmul 0 0 a b ha hb
    rwa [add_zero] at h

omit [Fact p.Prime] in
private lemma w907543 {Γ : ℕ} (hΓ : 2 * m ≤ Γ) (I : v174850 fun _ : κ => m + 1) :
    ((index p m Γ I : ℕ) : ℤ) = Finsupp.weight
      (fun v : v973332 (fun _ : κ => m + 1) => (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) I := by
  rw [index, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have w573381 : v.1.2 < m + 1 := v.2
  rw [smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega)]
  push_cast
  ring

end Graded

section w875754
variable (p : ℕ) [Fact p.Prime] (m δ : ℕ) (K S : Type) [Field K] [CommRing S] [Algebra K S]

private def w146028 (u : WittVector p S) (a : ℤ) : Submodule K S :=
  if a < 0 then ⊥ else
    (w714333 p K (m + 1) (fun _ : Unit => u) ((a.toNat : ℝ) / (p : ℝ) ^ m)).comap
      (LinearMap.mulLeft K (u.coeff 0 ^ (δ * a.toNat)))

end w875754

theorem w578079 : w004678 := by
  intro w862524 hSub hInv p _ m Γ δ n K S ι _ _ _ _ e u u₁ J I hΓ hδ hn hu
  classical
  intro M
  obtain ⟨hmono, w313712, w602226, hgen, -⟩ := w862524 p K (m + 1) Unit S (fun _ => u)
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have w527694 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp m
  have w641280 : u.coeff 0 ∈ w714333 p K (m + 1) (fun _ : Unit => u) (1 / (p : ℝ) ^ m) := by
    refine hmono (le_of_eq ?_) (hgen () 0 (Nat.succ_pos m))
    rw [div_eq_div_iff (ne_of_gt (pow_pos hp _)) (ne_of_gt w527694)]
    push_cast
    ring
  have w462571 : ∀ k : ℕ, u.coeff 0 ^ (δ * k) ∈
      w714333 p K (m + 1) (fun _ : Unit => u) ((k : ℝ) / (p : ℝ) ^ m) := by
    intro k
    obtain rfl | rfl : δ = 0 ∨ δ = 1 := by omega
    · rw [zero_mul, pow_zero]
      exact hmono (by positivity) w313712
    · rw [one_mul]
      induction k with
      | zero => simpa using w313712
      | succ k ih =>
        rw [pow_succ]
        refine hmono (le_of_eq ?_) (w602226 _ _ _ _ ih w641280)
        push_cast
        ring
  let Φ := w146028 p m δ K S u
  have hΦ : Monotone Φ := by
    intro a b hab
    simp only [Φ, w146028]
    split_ifs with ha hb hb
    · exact le_rfl
    · exact bot_le
    · exfalso; omega
    · intro s hs
      rw [Submodule.mem_comap, LinearMap.mulLeft_apply] at hs ⊢
      have hle : a.toNat ≤ b.toNat := Int.toNat_le_toNat hab
      have he : δ * b.toNat = δ * (b.toNat - a.toNat) + δ * a.toNat := by
        rw [← mul_add, Nat.sub_add_cancel hle]
      rw [he, pow_add, mul_assoc]
      refine hmono (le_of_eq ?_) (w602226 _ _ _ _ (w462571 _) hs)
      rw [Nat.cast_sub hle]
      ring
  have w220635 : (1 : S) ∈ Φ 0 := by
    simp only [Φ, w146028, lt_irrefl, ↓reduceIte, Submodule.mem_comap, LinearMap.mulLeft_apply]
    simpa using w313712
  have w705282 : ∀ a b, Φ a * Φ b ≤ Φ (a + b) := by
    intro a b
    refine Submodule.mul_le.2 fun y hy z hz => ?_
    simp only [Φ, w146028] at hy hz ⊢
    split_ifs at hy with ha
    · rw [(Submodule.mem_bot K).1 hy, zero_mul]
      exact zero_mem _
    split_ifs at hz with hb
    · rw [(Submodule.mem_bot K).1 hz, mul_zero]
      exact zero_mem _
    rw [if_neg (by omega)]
    rw [Submodule.mem_comap, LinearMap.mulLeft_apply] at hy hz ⊢
    have he : δ * (a + b).toNat = δ * a.toNat + δ * b.toNat := by
      rw [Int.toNat_add (by omega) (by omega), mul_add]
    rw [he, pow_add]
    have h := w602226 _ _ _ _ hy hz
    rw [show u.coeff 0 ^ (δ * a.toNat) * u.coeff 0 ^ (δ * b.toNat) * (y * z) =
      u.coeff 0 ^ (δ * a.toNat) * y * (u.coeff 0 ^ (δ * b.toNat) * z) by ring]
    refine hmono (le_of_eq ?_) h
    rw [Int.toNat_add (by omega) (by omega)]
    push_cast
    ring
  obtain ⟨w081924, w948489, hsub⟩ := hSub p m K S (Option ι) Φ
    (fun v => (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) hΦ w220635 w705282
  have hP := w639980 (p := p) hΦ w220635 w081924 w948489
  have hY : ∀ o, v897839 (p := p) Φ (fun v : v973332 (fun _ : Option ι => m + 1) =>
      (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) Γ (w317477 p (fun _ : Option ι => m + 1) S o) :=
    fun o => w674806 w220635 (fun _ => rfl) o
  set h : WittVector p (v129527 S fun _ : Option ι => m + 1) := (δ : WittVector p _) *
    WittVector.map (C : S →+* v129527 S fun _ : Option ι => m + 1) u₁ *
      w317477 p (fun _ : Option ι => m + 1) S none with w362091
  have hh : v897839 (p := p) Φ (fun v : v973332 (fun _ : Option ι => m + 1) =>
      (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) ((Γ : ℤ) - 1) h := by
    obtain rfl | rfl : δ = 0 ∨ δ = 1 := by omega
    · rw [w362091, Nat.cast_zero, zero_mul, zero_mul]
      exact w458345 _
    · rw [w362091, Nat.cast_one, one_mul]
      have hu₁ : v897839 (p := p) Φ (fun v : v973332 (fun _ : Option ι => m + 1) =>
          (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) (-1)
          (WittVector.map (C : S →+* v129527 S fun _ : Option ι => m + 1) u₁) :=
        w054283 fun j hj => by
          have hcast : (-((p : ℤ) ^ j * (-1 - 2 * (j : ℤ)))) = (((2 * j + 1) * p ^ j : ℕ) : ℤ) := by
            push_cast
            ring
          simp only [Φ]
          rw [hcast]
          unfold w146028
          rw [if_neg (Int.natCast_nonneg _).not_gt, Submodule.mem_comap, LinearMap.mulLeft_apply,
            Int.toNat_natCast, one_mul]
          exact hInv p m K S u u₁ hu j hj
      exact v897839.mono hΦ (w948489 _ _ _ _ hu₁ (hY none)) (by linarith)
  have w767044 := hh.mono hΦ (by omega : (0 : ℤ) ≤ (Γ : ℤ) - 1)
  have hη : ∀ o, v897839 (p := p) Φ (fun v : v973332 (fun _ : Option ι => m + 1) =>
      (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) Γ (w192397 p m u₁ e δ n o) := by
    intro o
    cases o with
    | none => exact hY none
    | some l =>
      obtain ⟨c, hc, hW⟩ := hP.w711600 w767044 (e l) hn
      have w799057 : w192397 p m u₁ e δ n (some l) =
          (1 + w317477 p (fun _ : Option ι => m + 1) S (some l) +
            ((e l : ℤ) : WittVector p (v129527 S fun _ : Option ι => m + 1)) * h) *
            w700826 p h (-e l) n - 1 := rfl
      rw [w799057, w700826, neg_neg, hW]
      set E : WittVector p (v129527 S fun _ : Option ι => m + 1) := Int.cast (e l) with hE
      have w203611 := hP.v456241 (e l)
      rw [← hE] at w203611
      rw [show (1 + w317477 p (fun _ : Option ι => m + 1) S (some l) + E * h) *
          (1 - E * h + h ^ 2 * c) - 1 =
        w317477 p (fun _ : Option ι => m + 1) S (some l) * (1 - E * h + h ^ 2 * c) +
          h * h * (c - E * E + E * h * c) by ring]
      have hT := hP.add _ _ (hP.v121055 hP.one (hP.mul _ _ w203611 w767044)) (hP.mul _ _ (hP.pow w767044 2) hc)
      have hc' := hP.add _ _ (hP.v121055 hc (hP.mul _ _ w203611 w203611)) (hP.mul _ _ (hP.mul _ _ w203611 w767044) hc)
      have h1 := w948489 _ _ _ _ (hY (some l)) hT
      have h2 := w948489 _ _ _ _ (w948489 _ _ _ _ hh hh) hc'
      exact (w081924 _ _ _ (v897839.mono hΦ h1 (by linarith)) (v897839.mono hΦ h2 (by linarith))).1
  have w573381 := hsub (Option ι) (fun _ => (Γ : ℤ)) (w192397 p m u₁ e δ n) hη J I
  have hv' : M ∈ Φ ((index p m Γ I : ℤ) - index p m Γ J) := by
    rw [w907543 (by omega) I, w907543 (by omega) J]
    exact w573381
  have hnz : M ≠ 0 → 0 ≤ (index p m Γ I : ℤ) - index p m Γ J := by
    intro hM
    simp only [Φ, w146028] at hv'
    split_ifs at hv' with hneg
    · exact absurd ((Submodule.mem_bot K).1 hv') hM
    · omega
  refine ⟨fun hM => by have := hnz hM; omega, fun a ha => ?_⟩
  by_cases hM : M = 0
  · rw [hM, mul_zero]
    exact zero_mem _
  have h0 := hnz hM
  have hle := hΦ (show (index p m Γ I : ℤ) - index p m Γ J ≤ (a : ℤ) by omega) hv'
  simp only [Φ, w146028] at hle
  rw [if_neg (by omega), Submodule.mem_comap, LinearMap.mulLeft_apply, Int.toNat_natCast] at hle
  exact hle

end w439130.w078010

end

noncomputable section
namespace w439130.w078010.w768940
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492 w439130.w078010

variable {p : ℕ} [Fact p.Prime]

def w347241 {κ κ' : Type} (n : ℕ) (f : κ' → κ) (v : v973332 fun _ : κ' => n) : v973332 fun _ : κ => n :=
  ⟨(f v.1.1, v.1.2), v.2⟩

omit [Fact p.Prime] in
theorem w772912 {κ κ' : Type} {n : ℕ} (f : κ' → κ) (a : v174850 fun _ : κ' => n) :
    v957260 p (1 : κ → ℝ) (Finsupp.mapDomain (w347241 n f) a) = v957260 p 1 a := by
  unfold v957260
  rw [Finsupp.weight_apply, Finsupp.weight_apply]
  exact (Finsupp.sum_mapDomain_index (h :=
      fun (i : v973332 fun _ : κ => n) (c : ℕ) => c • ((1 : κ → ℝ) i.1.1 * w269440 p i))
    (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)).trans rfl

theorem w701161 {κ κ' R : Type} [CommRing R] {n : ℕ} (f : κ' → κ) {γ γ' : ℝ} (h : γ ≤ γ')
    {P : v129527 R fun _ : κ' => n} (hP : P ∈ w271546 p (fun _ : κ' => n) R 1 γ) :
    rename (w347241 n f) P ∈ w271546 p (fun _ : κ => n) R 1 γ' := by
  rw [w606670] at hP ⊢
  intro b hb
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ P b (mem_support_iff.1 hb)
  rw [w772912]
  exact (hP u (mem_support_iff.2 hu)).trans h

theorem w550806 {κ κ' R : Type} [CommRing R] {n : ℕ} (f : κ' → κ) {γ : ℝ}
    {P : v129527 R fun _ : κ' => n}
    (hP : P ∈ w360719 p (fun _ : κ' => n) R 1 γ) :
        rename (w347241 n f) P ∈ w360719 p (fun _ : κ => n) R 1 γ := by
  rw [w910113] at hP ⊢
  intro b hb
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ P b (mem_support_iff.1 hb)
  rw [w772912]
  exact hP u (mem_support_iff.2 hu)

end w768940

open MvPolynomial

theorem w562330 : w768940 := by
  intro p _ K S κ κ' _ _ _ n k k' r e hk y hy
  obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.1 hy
  refine Submodule.mem_map.2 ⟨rename (w768940.w347241 n e) P,
    ⟨w768940.w550806 e hP.1, w768940.w701161 e (Nat.cast_le.2 hk) hP.2⟩, ?_⟩
  show aeval _ (rename _ P) = aeval _ P
  rw [aeval_rename]
  rfl

end w439130.w078010

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492
open w439130.w966260.v542217 (w007973 w092630)
open w439130.V.v748001 (w714333 w130144)

namespace w229084

theorem w796526 (w727006 : v748001.w800262) {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    [CharP K p] {n : ℕ}
    {η S : Type} [CommRing S] [Algebra K S] {w : η → WittVector p S} {c c' : ℝ} (h : c ≤ c')
    {a : WittVector p S} (ha : w130144 p K n w c a) : w130144 p K n w c' a := fun j hj =>
  (w727006 p K n η S w).1 (by gcongr) (ha j hj)

theorem w731893 (w727006 : v748001.w800262) {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    [CharP K p] {n : ℕ}
    {η S : Type} [CommRing S] [Algebra K S] {w : η → WittVector p S} {s r : ℕ} {φ : Type}
    (P : w308973 s r φ)
    (z : v295377 s r φ (WittVector p S)) (g j : ℕ) (hν : ∀ l a, w130144 p K n w g (z.ν l a))
    (l : Fin s ⊕ Fin r)
    (a : Fin (s + r)) : w130144 p K n w g (P.v761929 z j l a) := by
  have hint := (w727006 p K n η S w).2.2.2.2.1
  have h0 : w130144 p K n w g (0 : WittVector p S) :=
    w796526 w727006 (Nat.cast_nonneg g) (by simpa using hint 0)
  have h1 : w130144 p K n w g (1 : WittVector p S) :=
    w796526 w727006 (Nat.cast_nonneg g) (by simpa using hint 1)
  unfold w308973.v761929
  split_ifs
  · exact hν _ _
  · exact h1
  · exact h0

end w229084

theorem w351430 : w229084 := by
  intro w727006 normal w039507 weight w713816 p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w
      𝔅 I hC hΓ hk
    w285542 hI hN
  have hsize := hC.size
  have hT := hC.degree_lt
  have hg3 : g * g ≤ (g + 1) ^ 3 := by nlinarith [Nat.zero_le g]
  have hg1 : g + 1 ≤ (g + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  have hgk : g ≤ k := by omega
  have hle : ((g : ℕ) : ℝ) ≤ ((2 * g : ℕ) : ℝ) := by exact_mod_cast (by omega : g ≤ 2 * g)
  set A : Finset (Fin (s + r)) := Finset.univ.filter (fun a => (a : ℕ) < s) with hA
  have key := normal p m Γ θ' θ k (2 * g) K S (Fin s) (Fin r) (Fin (s + r)) η ρ Q z.x
      (P.w046266 z s) A w 𝔅 I hΓ
    ?_ ?_ ?_ ?_ ?_ ?_ w285542 hI ?_
  · have hrel : w712334 p K (m + 1) k (fun i : Fin r × Option A =>
        i.2.elim (w092630 p K z.x (ρ i.1))
          fun a => ∑ l, w092630 p K z.x (pderiv l (ρ i.1)) * P.w046266 z s l a) ≤
              w573508 p m k ρ z := by
      have h := w713816 p K S (Fin r × Option (Fin s)) (Fin r × Option A) (m + 1) k k
        (v064536 (fun i => (ρ i).map (WittVector.map (algebraMap K S))) z)
        (fun i => (i.1, i.2.map fun a : A => ⟨a.1, (Finset.mem_filter.1 a.2).2⟩)) le_rfl
      unfold w573508
      convert h using 2
      funext ⟨i, a⟩
      rcases a with _ | ⟨a, ha⟩
      · simp [v064536, w092630, eval_map]
      · have ha' : (a : ℕ) < s := (Finset.mem_filter.1 ha).2
        simp only [Option.elim, Function.comp_apply, v064536, w308973.w046266, w308973.v761929,
          ha', and_self, ↓reduceDIte, pderiv_map, eval_map]
        rfl
    exact (mul_le_mul' (sup_le_sup_left hrel _) le_rfl) key
  · simp; omega
  · intro i; exact (hC.equations i).trans hgk
  · refine weight p m K (Fin s ⊕ Fin r) Q k fun b hb => ?_
    have hsr : (s + r) * (D + 1) ≤ k :=
      (Nat.mul_le_mul (by omega : s + r ≤ g) (by omega : D + 1 ≤ g)).trans (by omega)
    calc ∑ l, w731930 p b l ≤ ∑ _l : Fin s ⊕ Fin r, (D + 1) * p ^ m :=
          Finset.sum_le_sum fun l _ => hC.w113122.2.1 b hb l
      _ = (s + r) * (D + 1) * p ^ m := by simp [mul_assoc]
      _ ≤ k * p ^ m := Nat.mul_le_mul_right _ hsr
  · exact w039507 p m K (Fin s) (Fin r) ρ θ θ g k Q le_rfl hgk hC.w314307
  · intro l
    have hx : w130144 p K (m + 1) w g (z.x l) := (hC.elements.1 l).1
    refine ⟨w229084.w796526 w727006 hle hx, fun a => ?_⟩
    have h := (w727006 p K (m + 1) η S w).2.2.2.2.2.2.1 g g _ _ hx
      (w229084.w731893 w727006 P z g s (fun l a => (hC.elements.1 l).2 a) l a)
    show w130144 p K (m + 1) w ((2 * g : ℕ) : ℝ) (z.x l * P.v761929 z s l a)
    rw [two_mul]
    exact h
  · obtain ⟨h1, a', ha', h2⟩ := hC.w316947
    exact ⟨w229084.w796526 w727006 hle h1, a', ha', w229084.w796526 w727006 hle h2⟩
  · have hc : Aᶜ = Finset.univ.filter (fun i : Fin (s + r) => s ≤ (i : ℕ)) := by
      ext i
      simp [hA]
    rw [hc]
    have h1 := Nat.mul_le_mul_right (p ^ m) hC.w849280.2.2.1
    rw [add_mul, add_mul] at h1
    omega

end w439130.w078010

end
