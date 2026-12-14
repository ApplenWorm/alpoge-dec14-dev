import P.M72512
import P.M12801
import P.M79885

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492
open w439130.w966260.v542217 (w007973)
open w439130.V.v748001 (w714333 w130144)

private lemma w010993 {p : ℕ} {n : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (I : v174850 fun _ : κ => n) :
    ∑ k, w731930 p I k = Finsupp.weight (fun v : v973332 fun _ : κ => n => p ^ v.1.2) I := by
  simp only [w731930, Finsupp.weight_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [smul_eq_mul, Finset.sum_ite_eq]

private lemma w467248 {p m : ℕ} [Fact p.Prime] {ζ : Type} (b : v174850 fun _ : ζ => m + 1) :
    v957260 p 1 b * (p : ℝ) ^ m = (Finsupp.weight (fun v : v973332 fun _ : ζ => m + 1 => p ^ v.1.2) b :
            ℕ) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [v957260, Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [w269440, Pi.one_apply, one_mul, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  field_simp
  ring

private lemma w068403 {p m Γ : ℕ} {κ : Type} (hΓ : 2 * m + 2 ≤ Γ)
    (I : v174850 fun _ : κ => m + 1) :
    2 * Finsupp.weight (fun v : v973332 fun _ : κ => m + 1 => p ^ v.1.2) I ≤ index p m Γ I := by
  simp only [index, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have w573381 : v.1.2 < m + 1 := v.2
  have : 2 ≤ Γ - 2 * v.1.2 := by omega
  simp only [smul_eq_mul]
  calc 2 * (I v * p ^ v.1.2) = I v * (p ^ v.1.2 * 2) := by ring
    _ ≤ I v * (p ^ v.1.2 * (Γ - 2 * v.1.2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)

private lemma w819762 (hS : v748001.w800262) {p : ℕ} [Fact p.Prime] {m : ℕ}
    {K S ι κ η : Type}
    [Field K] [CharP K p] [CommRing S] [Algebra K S] [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {w : η → WittVector p S} {C : ℕ} (v : Matrix ι κ (WittVector p S))
    (w573381 : ∀ l a, w130144 p K (m + 1) w (C : ℕ) (v l a)) (I : v174850 fun _ : κ => m + 1)
    (M : w007973 K (m + 1) (ι × κ)) (hM : ∀ b ∈ M.support, ∀ k, ∑ i, w731930 p b (i, k) = w731930 p I k) :
    ev K _ (fun q => v q.1 q.2) M ∈ w714333 p K (m + 1) w
      (C * ((Finsupp.weight (fun z : v973332 fun _ : κ => m + 1 => p ^ z.1.2) I : ℕ) /
          (p : ℝ) ^ m)) := by
  have w527694 : (0 : ℝ) < (p : ℝ) ^ m := by
    have := (Fact.out : p.Prime).pos; positivity
  have w795580 : M ∈ w271546 p (fun _ : ι × κ => m + 1) K 1
      ((Finsupp.weight (fun z : v973332 fun _ : κ => m + 1 => p ^ z.1.2) I : ℕ) / (p : ℝ) ^ m) := by
    rw [w271546, mem_restrictSupport_iff]
    intro b hb
    have h1 := w467248 (p := p) (m := m) b
    have h2 : Finsupp.weight (fun z : v973332 fun _ : ι × κ => m + 1 => p ^ z.1.2) b =
        Finsupp.weight (fun z : v973332 fun _ : κ => m + 1 => p ^ z.1.2) I := by
      rw [← w010993, ← w010993, Fintype.sum_prod_type, Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => hM b hb k
    change v957260 p 1 b ≤ _
    rw [le_div_iff₀ w527694, h1, h2]
  have hmem : ev K _ (fun q => v q.1 q.2) M ∈ w714333 p K (m + 1) (fun q : ι × κ => v q.1 q.2)
      ((Finsupp.weight (fun z : v973332 fun _ : κ => m + 1 => p ^ z.1.2) I : ℕ) / (p : ℝ) ^ m) :=
    Submodule.mem_map_of_mem w795580
  exact (hS p K (m + 1) η S w).2.2.2.2.2.2.2 (ι × κ) _ C _ (fun q => w573381 q.1 q.2) hmem

private lemma w115614 (hS : v748001.w800262) {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    [CharP K p] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S] {w : η → WittVector p S} {a : ℝ}
    {z : S} (hz : z ∈ w714333 p K n w a) (r : ℕ) : z ^ r ∈ w714333 p K n w (r * a) := by
  induction r with
  | zero => simpa using (hS p K n η S w).2.1
  | succ r ih =>
    rw [pow_succ]
    have := (hS p K n η S w).2.2.1 _ _ _ _ ih hz
    convert this using 2
    push_cast
    ring

private lemma w745283 (hS : v748001.w800262) {p : ℕ} [Fact p.Prime] {m : ℕ} {K : Type}
    [Field K]
    [CharP K p] {η S : Type} [CommRing S] [Algebra K S] {w : η → WittVector p S} {c : ℕ}
    {a : WittVector p S} (h : w130144 p K (m + 1) w (c : ℕ) a) (r : ℕ) :
    a.coeff 0 ^ (r * p ^ m) ∈ w714333 p K (m + 1) w ((r * c : ℕ) : ℝ) := by
  have h0 := w115614 hS (h 0 (Nat.succ_pos m)) (r * p ^ m)
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  convert h0 using 2
  push_cast
  field_simp
  ring

theorem w518863 : w677243 := by
  intro hS hL hId w969528 p _ m Γ θ D k c ε N δ K S ι κ η _ _ _ _ _ _ Q e x u' t u u₁ y v w w181343 hu₁
  classical
  obtain ⟨hΓ, hk, -, -, hδ, -, -, w573381, hu, -, hy⟩ := w181343
  have hδ1 : δ ≤ 1 := by rcases hδ with h | h <;> omega
  have w527694 : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have w267003 : (0 : ℝ) < (p : ℝ) ^ m := by exact_mod_cast w527694
  have hn2 : 2 ≤ (θ + 1) * p ^ m + 1 := by
    have : 1 * p ^ m ≤ (θ + 1) * p ^ m := Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix (Option ι) κ (WittVector p S), ∀ o a, Y o a = y (o, a) :=
    ⟨fun o a => y (o, a), fun _ _ => rfl⟩
  have w482259 : v = w611353 p x u₁ e δ * Y := by
    ext l a
    rw [Matrix.mul_apply, Fintype.sum_option]
    simp only [w611353, Option.elim_none, Option.elim_some, hY, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have key : v l a = x l * y (some l, a) * (u * u₁) + u₁ * (e l : WittVector p S) * x l * y
        (none, a) := by
      have h1 : v l a = u₁ * (u * v l a) := by rw [← mul_assoc, mul_comm u₁ u, hu₁, one_mul]
      rw [h1, w573381 l a]
      ring
    rw [key, hu₁, mul_one]
    rcases hδ with ⟨rfl, -⟩ | ⟨rfl, h0⟩
    · push_cast
      ring
    · rw [h0]
      push_cast
      ring
  obtain ⟨w878357, w356909, w064145⟩ := hL p m Γ K (Option ι) κ (by omega)
  have w040005 : ∀ J' I, ev K _ (fun q => Y q.1 q.2) (w878357 J' I) ≠ 0 → index p m Γ J' ≤
      index p m Γ I := by
    intro J' I h
    have w713276 : w878357 J' I ≠ 0 := fun h0 => h (by rw [h0, map_zero])
    obtain ⟨b, hb⟩ : (w878357 J' I).support.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (by rwa [Ne, MvPolynomial.support_eq_empty])
    have := (w356909 J' I b hb).2.2
    omega
  have w608649 : ∀ J J', (ev K _ (w192397 p m u₁ e δ ((θ + 1) * p ^ m + 1)) (monomial J 1)).coeff
      J' ≠ 0 →
      index p m Γ J ≤ index p m Γ J' := by
    intro J J' h
    obtain ⟨h1, -⟩ := w969528 p m Γ δ ((θ + 1) * p ^ m + 1) K S ι e u u₁ J J' hΓ hδ1 hn2 hu₁
    exact h1 h
  have hWr : ∀ I : v174850 fun _ : κ => m + 1, index p m Γ I < (θ + 1) * p ^ m →
      ((Finsupp.weight (fun z : v973332 fun _ : κ => m + 1 => p ^ z.1.2) I : ℕ) : ℝ) / (p : ℝ) ^ m ≤
          θ + 1 := by
    intro I hI
    have := w068403 (p := p) hΓ I
    rw [div_le_iff₀ w267003]
    have hle : Finsupp.weight (fun z : v973332 fun _ : κ => m + 1 => p ^ z.1.2) I ≤
        (θ + 1) * p ^ m := by omega
    exact_mod_cast hle
  refine ⟨fun J I => if index p m Γ I < (θ + 1) * p ^ m then
    ∑ J' ∈ (w578634 p m x (w611353 p x u₁ e δ) Q).support,
      (ev K _ (w192397 p m u₁ e δ ((θ + 1) * p ^ m + 1)) (monomial J 1)).coeff J' *
        ev K _ (fun q => Y q.1 q.2) (w878357 J' I) else 0, ?_, ?_, ?_, ?_⟩
  · intro I hI
    rw [w482259, (w064145 S Y I).1 ι x _ Q]
    simp only [if_pos hI, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J' _ => ?_
    by_cases h2 : ev K _ (fun q => Y q.1 q.2) (w878357 J' I) = 0
    · simp [h2]
    · have hle := w040005 J' I h2
      rw [hId p m Γ δ ((θ + 1) * p ^ m + 1) K S ι Q e x u₁ J' hΓ (by omega), Finset.sum_mul]
      exact Finset.sum_congr rfl fun J _ => by ring
  · intro J I h
    simp only at h
    split_ifs at h with hI
    · obtain ⟨J', -, w713276⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp w713276
      exact (w608649 _ _ h1).trans (w040005 _ _ h2)
    · exact absurd rfl h
  · intro J I a ha
    simp only
    split_ifs with hI
    swap
    · rw [mul_zero]; exact Submodule.zero_mem _
    rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun J' _ => ?_
    by_cases h2 : ev K _ (fun q => Y q.1 q.2) (w878357 J' I) = 0
    · rw [h2, mul_zero, mul_zero]; exact Submodule.zero_mem _
    have hle := w040005 J' I h2
    obtain ⟨-, hP⟩ := w969528 p m Γ δ ((θ + 1) * p ^ m + 1) K S ι e u u₁ J J' hΓ hδ1 hn2 hu₁
    have hP1 := hP ((θ + 1) * p ^ m) (by omega)
    have w157548 : ((((θ + 1) * p ^ m : ℕ) : ℝ) / (p : ℝ) ^ m) = θ + 1 := by
      push_cast
      field_simp
    rw [w157548, show δ * ((θ + 1) * p ^ m) = δ * (θ + 1) * p ^ m by ring] at hP1
    have w106157 := (hS p K (m + 1) η S w).2.2.2.2.2.2.2 Unit (fun _ => u) c _ (fun _ => hu.1) hP1
    obtain ⟨u₁', w204972, w704941⟩ := hu.2
    have w760437 : u₁ = u₁' := by
      calc u₁ = u₁ * (u * u₁') := by rw [w204972, mul_one]
        _ = (u * u₁) * u₁' := by ring
        _ = u₁' := by rw [hu₁, one_mul]
    have w679466 : w130144 p K (m + 1) w (c : ℕ) u₁ := by rw [w760437]; exact w704941
    have hb := w745283 hS w679466 (δ * (θ + 1))
    have w055743 : u.coeff 0 * u₁.coeff 0 = 1 := by
      rw [← WittVector.mul_coeff_zero, hu₁, WittVector.one_coeff_zero]
    have hM₁ : (ev K _ (w192397 p m u₁ e δ ((θ + 1) * p ^ m + 1)) (monomial J 1)).coeff J' =
        u₁.coeff 0 ^ (δ * (θ + 1) * p ^ m) * (u.coeff 0 ^ (δ * (θ + 1) * p ^ m) *
          (ev K _ (w192397 p m u₁ e δ ((θ + 1) * p ^ m + 1)) (monomial J 1)).coeff J') := by
      rw [← mul_assoc, ← mul_pow, mul_comm (u₁.coeff 0), w055743, one_pow, one_mul]
    have w046200 := (hS p K (m + 1) η S w).2.2.1 _ _ _ _ hb w106157
    rw [← hM₁] at w046200
    have w959506 := w819762 (m := m) (w := w) (C := c) hS Y
      (fun o a => by rw [hY]; exact hy _) I (w878357 J' I) fun b hb k => (w356909 J' I b hb).2.1 k
    have hua := w745283 hS hu.1 a
    have w264725 := (hS p K (m + 1) η S w).2.2.1 _ _ _ _ hua
      ((hS p K (m + 1) η S w).2.2.1 _ _ _ _ w046200 w959506)
    refine (hS p K (m + 1) η S w).1 ?_ w264725
    have hW := hWr I hI
    have hX : 2 ≤ c + k + 2 := by omega
    have w083233 : a * c + δ * (θ + 1) * c + c * (θ + 1) + c * (θ + 1) ≤ (c + k + 2) ^ 5 := by
      have w367382 : δ * (θ + 1) ≤ θ + 1 := by
        calc δ * (θ + 1) ≤ 1 * (θ + 1) := Nat.mul_le_mul_right _ hδ1
          _ = θ + 1 := one_mul _
      have h1 : a * c ≤ (c + k + 2) * (c + k + 2) := Nat.mul_le_mul (by omega) (by omega)
      have h2 : δ * (θ + 1) * c ≤ (c + k + 2) * (c + k + 2) := Nat.mul_le_mul (by omega) (by omega)
      have h3 : c * (θ + 1) ≤ (c + k + 2) * (c + k + 2) := Nat.mul_le_mul (by omega) (by omega)
      have h4 : 4 ≤ (c + k + 2) ^ 3 :=
        calc 4 ≤ 2 ^ 3 := by norm_num
          _ ≤ (c + k + 2) ^ 3 := Nat.pow_le_pow_left hX 3
      calc a * c + δ * (θ + 1) * c + c * (θ + 1) + c * (θ + 1)
          ≤ 4 * ((c + k + 2) * (c + k + 2)) := by omega
        _ ≤ (c + k + 2) ^ 3 * ((c + k + 2) * (c + k + 2)) := Nat.mul_le_mul_right _ h4
        _ = (c + k + 2) ^ 5 := by ring
    have w673740 : (c : ℝ) * (((Finsupp.weight (fun z : v973332 fun _ : κ => m + 1 => p ^ z.1.2) I :
        ℕ) : ℝ) /
        (p : ℝ) ^ m) ≤ (c : ℝ) * (θ + 1) := mul_le_mul_of_nonneg_left hW (by positivity)
    have w555264 : ((a * c + δ * (θ + 1) * c + c * (θ + 1) + c * (θ + 1) : ℕ) : ℝ) ≤
        (((c + k + 2) ^ 5 : ℕ) : ℝ) := by exact_mod_cast w083233
    push_cast at w555264 w673740 ⊢
    linarith
  · intro J I hJI
    simp only
    split_ifs with hI
    swap
    · rw [mul_zero]; exact Submodule.zero_mem _
    rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun J' _ => ?_
    by_cases h2 : ev K _ (fun q => Y q.1 q.2) (w878357 J' I) = 0
    · rw [h2, mul_zero, mul_zero]; exact Submodule.zero_mem _
    have hle := w040005 J' I h2
    obtain ⟨-, hP⟩ := w969528 p m Γ δ ((θ + 1) * p ^ m + 1) K S ι e u u₁ J J' hΓ hδ1 hn2 hu₁
    have hP1 := hP (p ^ m) (by omega)
    have w157548 : (((p ^ m : ℕ) : ℝ) / (p : ℝ) ^ m) = 1 := by
      push_cast
      exact div_self (ne_of_gt w267003)
    rw [w157548] at hP1
    set F := Sum.elim (Sum.elim (fun o : Option ι => o.elim u u') t) y with hF
    have hgen := (hS p K (m + 1) _ S F).2.2.2.1
    have huF : w130144 p K (m + 1) F ((1 : ℕ) : ℝ) u := by
      simpa [hF] using hgen (Sum.inl (Sum.inl none))
    have w887421 := (hS p K (m + 1) _ S F).2.2.2.2.2.2.2 Unit (fun _ => u) 1 _ (fun _ => huF) hP1
    have w582939 := w819762 (m := m) (w := F) (C := 1) hS Y
      (fun o a => by rw [hY]; simpa [hF] using hgen (Sum.inr (o, a))) I (w878357 J' I)
      fun b hb k => (w356909 J' I b hb).2.1 k
    have w264725 := (hS p K (m + 1) _ S F).2.2.1 _ _ _ _ w887421 w582939
    rw [← mul_assoc]
    refine (hS p K (m + 1) _ S F).1 ?_ w264725
    have hW := hWr I hI
    have w083233 : θ + 2 ≤ (k + 2) ^ 5 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (k + 2))
    have w555264 : ((θ + 2 : ℕ) : ℝ) ≤ (((k + 2) ^ 5 : ℕ) : ℝ) := by exact_mod_cast w083233
    push_cast at w555264 ⊢
    linarith

end w439130.w078010

end

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492
open w439130.V.v748001 (w714333 w130144)

namespace w903564

variable {p : ℕ} [Fact p.Prime] {K S η : Type} [Field K] [CommRing S] [Algebra K S] {n : ℕ}
  {w : η → WittVector p S}

theorem w251555 {r r' : ℝ} (h : r ≤ r') : w714333 p K n w r ≤ w714333 p K n w r' :=
  Submodule.map_mono fun _ hQ => w606670.2 fun a ha => (w606670.1 hQ a ha).trans h

theorem w732725 : (1 : S) ∈ w714333 p K n w 0 := by
  have h := w539713 (Submodule.zero_mem (w271546 p (fun _ : η => n) K 1 0)) 0
  rw [pow_zero, Nat.cast_zero, zero_mul] at h
  exact ⟨1, h, map_one (ev K _ w)⟩

theorem w346921 {r r' : ℝ} {y z : S} (hy : y ∈ w714333 p K n w r)
    (hz : z ∈ w714333 p K n w r') :
    y * z ∈ w714333 p K n w (r + r') := by
  obtain ⟨Q, hQ, rfl⟩ := hy
  obtain ⟨R, hR, rfl⟩ := hz
  exact ⟨Q * R, w294710 hQ hR, map_mul (ev K _ w) Q R⟩

variable (p K n w)

def w680782 (σ : Type) (r : ℝ) : Submodule K (MvPolynomial σ S) where
  carrier := {g | ∀ I, g.coeff I ∈ w714333 p K n w r}
  add_mem' := fun hg hh I => by
    simpa [AddMonoidAlgebra.coeff_add] using Submodule.add_mem _ (hg I) (hh I)
  zero_mem' := fun I => by simp [AddMonoidAlgebra.coeff_zero]
  smul_mem' := fun a g hg I => by rw [coeff_smul]; exact Submodule.smul_mem _ a (hg I)

variable {p K n w} {σ : Type}

theorem w081566 {r r' : ℝ} (h : r ≤ r') : w680782 p K n w σ r ≤ w680782 p K n w σ r' :=
  fun _ hg I => w251555 h (hg I)

theorem w878633 : (1 : MvPolynomial σ S) ∈ w680782 p K n w σ 0 := fun I => by
  classical
  rw [coeff_one]
  split_ifs
  · exact w732725
  · exact Submodule.zero_mem _

omit [Fact p.Prime] in
theorem w414096 {r : ℝ} {s : S} (hs : s ∈ w714333 p K n w r) :
    (C s : MvPolynomial σ S) ∈ w680782 p K n w σ r :=
  fun I => by
    classical
    rw [coeff_C]
    split_ifs
    · exact hs
    · exact Submodule.zero_mem _

theorem w437176 (v : σ) : (X v : MvPolynomial σ S) ∈ w680782 p K n w σ 0 := fun I => by
  classical
  rw [coeff_X]
  split_ifs
  · exact w732725
  · exact Submodule.zero_mem _

theorem w768173 {r r' : ℝ} {g h : MvPolynomial σ S} (hg : g ∈ w680782 p K n w σ r)
    (hh : h ∈ w680782 p K n w σ r') : g * h ∈ w680782 p K n w σ (r + r') := fun I => by
  classical
  rw [coeff_mul]
  exact Submodule.sum_mem _ fun x _ => w346921 (hg x.1) (hh x.2)

theorem w295077 {r : ℝ} {g : MvPolynomial σ S} (hg : g ∈ w680782 p K n w σ r) (k : ℕ) :
    g ^ k ∈ w680782 p K n w σ (k * r) := by
  induction k with
  | zero => simpa using w878633
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact w768173 ih hg

theorem w261075 {ι : Type} (s : Finset ι) (g : ι → MvPolynomial σ S) (r : ι → ℝ)
    (hg : ∀ i ∈ s, g i ∈ w680782 p K n w σ (r i)) : ∏ i ∈ s,
        g i ∈ w680782 p K n w σ (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w878633
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact w768173 (hg i (Finset.mem_insert_self i s))
      (ih fun i' hi' => hg i' (Finset.mem_insert_of_mem hi'))

theorem w180305 {τ : Type} (F : MvPolynomial τ ℤ) (f : τ → MvPolynomial σ S)
    (wt : τ → ℕ) {D : ℕ}
    (t : ℝ) (hF : IsWeightedHomogeneous wt F D)
    (hf : ∀ v ∈ F.vars, f v ∈ w680782 p K n w σ (wt v * t)) :
    aeval f F ∈ w680782 p K n w σ (D * t) := by
  rw [aeval_def, eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [eq_intCast, ← zsmul_eq_mul]
  refine zsmul_mem ?_ _
  have w728137 := w261075 a.support (fun i => f i ^ a i) (fun i => a i * (wt i * t))
    fun i hi => w295077 (hf i ((mem_vars_iff_mem_support i).2 ⟨a, ha, hi⟩)) (a i)
  refine w081566 (le_of_eq ?_) w728137
  rw [← hF (mem_support_iff.mp ha), Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [smul_eq_mul, Nat.cast_mul]
  ring

variable (p K n w σ)

def w057328 (N c : ℕ) (t : ℝ) (A : WittVector p (MvPolynomial σ S)) : Prop :=
  ∀ j < N, A.coeff j ∈ w680782 p K n w σ ((c * p ^ j : ℕ) * t)

variable {p K n w σ}

theorem w057328.add {N c : ℕ} {t : ℝ} {A B : WittVector p (MvPolynomial σ S)}
    (hA : w057328 p K n w σ N c t A)
    (hB : w057328 p K n w σ N c t B) : w057328 p K n w σ N c t (A + B) := fun j hj => by
  rw [WittVector.add_coeff]
  refine w180305 _ _ _ t (w439130.w966260.w451509.Loc.w679742 p c j) ?_
  rintro ⟨b, i⟩ w573381
  have hi : i < N := lt_of_lt_of_le (Finset.mem_range.1
      (Finset.mem_product.1 (WittVector.wittAdd_vars p j w573381)).2)
    (Nat.succ_le_of_lt hj)
  fin_cases b
  · simpa [w439130.w966260.w451509.Loc.w176423] using hA i hi
  · simpa [w439130.w966260.w451509.Loc.w176423] using hB i hi

theorem w057328.mul {N c : ℕ} {t : ℝ} {A B : WittVector p (MvPolynomial σ S)}
    (hA : w057328 p K n w σ N c t A)
    (hB : w057328 p K n w σ N 0 t B) : w057328 p K n w σ N c t (A * B) := fun j hj => by
  rw [WittVector.mul_coeff]
  have h := w439130.w966260.w451509.Loc.w362952 p c 0 j
  rw [add_zero] at h
  refine w180305 _ _ _ t h ?_
  rintro ⟨b, i⟩ w573381
  have hi : i < N := lt_of_lt_of_le (Finset.mem_range.1
      (Finset.mem_product.1 (WittVector.wittMul_vars p j w573381)).2)
    (Nat.succ_le_of_lt hj)
  fin_cases b
  · simpa [w439130.w966260.w451509.Loc.w176423] using hA i hi
  · simpa [w439130.w966260.w451509.Loc.w176423] using hB i hi

theorem w057328.v078602 {N c : ℕ} {t : ℝ} {ι : Type} (s : Finset ι)
    (A : ι → WittVector p (MvPolynomial σ S))
    (hA : ∀ i ∈ s, w057328 p K n w σ N c t (A i)) : w057328 p K n w σ N c t (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro j _
    rw [Finset.sum_empty, WittVector.zero_coeff]
    exact Submodule.zero_mem _
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hA i (Finset.mem_insert_self i s)).add
        (ih fun i' hi' => hA i' (Finset.mem_insert_of_mem hi'))

end w903564

open w903564 in
theorem w329651 : w903564 := by
  intro p _ m c d K S ι κ η _ _ _ _ _ x ν w Q I hQ hx hν
  classical
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = p / p ^ (m + 1) := ⟨_, rfl⟩
  have w428092 : ∀ (a : WittVector p S) (c' : ℕ), w130144 p K (m + 1) w c' a →
      w057328 p K (m + 1) w (v973332 fun _ : κ => m + 1) (m + 1) c' t (WittVector.map C a) := by
    intro a c' ha j hj
    have e : ((c' * p ^ j : ℕ) : ℝ) * t = c' * p ^ (j + 1) / p ^ (m + 1) := by
      rw [ht]; push_cast; ring
    rw [WittVector.map_coeff, e]
    exact w414096 (ha j hj)
  have huni : ∀ k, w057328 p K (m + 1) w (v973332 fun _ : κ => m + 1) (m + 1) 0 t
      (w317477 p (fun _ : κ => m + 1) S k) := by
    intro k j hj
    simp only [w317477, WittVector.coeff_mk, hj, ↓reduceDIte]
    simpa using w437176 (p := p) (K := K) (n := m + 1) (w := w) _
  have hX : ∀ l, w057328 p K (m + 1) w (v973332 fun _ : κ => m + 1) (m + 1) c t
      (WittVector.map C (x l) + ∑ k, WittVector.map C (ν l k) * w317477 p (fun _ : κ => m + 1) S k) :=
          fun l =>
    (w428092 _ _ (hx l)).add (w057328.v078602 _ _ fun k _ => (w428092 _ _ (hν l k)).mul (huni k))
  suffices h : w578634 p m x ν Q ∈ w680782 p K (m + 1) w (v973332 fun _ : κ => m + 1)
      ((c * d : ℕ) : ℝ) from h I
  unfold w578634 ev
  rw [aeval_def, eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  have w728137 := w261075 a.support _ (fun v => a v * ((c * p ^ v.1.2 : ℕ) * t))
    fun v _ => w295077 (hX v.1.1 v.1.2 v.2) (a v)
  refine w081566 ?_ w728137
  have w795580 := w606670.1 hQ a ha
  calc ∑ v ∈ a.support, (a v : ℝ) * ((c * p ^ v.1.2 : ℕ) * t) = c * v957260 p 1 a := by
        rw [v957260, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [ht]
        simp only [w269440, Pi.one_apply, Nat.cast_mul, Nat.cast_pow]
        ring
    _ ≤ c * d := mul_le_mul_of_nonneg_left w795580 (Nat.cast_nonneg c)
    _ = ((c * d : ℕ) : ℝ) := by push_cast; ring

end w439130.w078010

end
