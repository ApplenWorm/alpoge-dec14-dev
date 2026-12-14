import P.M54303
import Q.M31110
section

noncomputable section
namespace w403962.w560503
open w357961.w560388.w846893 MvPolynomial

variable {p : ℕ} {K : Type} [CommRing K] {ι : Type} {dep : ι → ℕ}

variable (p) in
private def w629505 (f : ι → ℤ) (v : v973332 dep) : ℤ := f v.1.1 * (p : ℤ) ^ v.1.2

private theorem w824308 (f : ι → ℤ) (a : v174850 dep) :
    Finsupp.weight (w629505 p (-f)) a = -Finsupp.weight (w629505 p f) a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, w629505, Pi.neg_apply, neg_mul, smul_neg,
    Finset.sum_neg_distrib]

private theorem w209810 [DecidableEq ι] (T : Finset ι) (a : v174850 dep) :
    Finsupp.weight (w629505 p fun l => if l ∈ T then (1 : ℤ) else 0) a = ∑ l ∈ T, (w731930 p a l :
        ℤ) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [w731930]
  | add a b ha hb =>
    rw [map_add, ha, hb, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [w731930, map_add, Nat.cast_add]
  | single v k =>
    by_cases h : v.1.1 ∈ T <;>
      simp [w731930, w629505, Finsupp.weight_single, h, Finset.sum_ite_eq, mul_ite]

private theorem w264191 [Fact p.Prime] {n : ℕ} (a : v174850 fun _ : ι => n) :
    v957260 p 1 a = (p : ℝ) / (p : ℝ) ^ n * (Finsupp.weight (w629505 p (1 : ι → ℤ)) a : ℝ) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [v957260]
  | add a b ha hb => rw [w763942, map_add, Int.cast_add, ha, hb]; ring
  | single v k =>
    simp only [v957260, Finsupp.weight_single, Pi.one_apply, one_mul, w269440, w629505, nsmul_eq_mul]
    push_cast
    ring

private theorem w530725 [Fact p.Prime] {f : ι → ℤ} (hf : ∀ l, 0 ≤ f l) {a : v174850
    dep}
    (ha : Finsupp.weight (w629505 p f) a ≤ 0) {v : v973332 dep} (w573381 : v ∈
        a.support) : f v.1.1 = 0 := by
  have hp : (0 : ℤ) < (p : ℤ) ^ v.1.2 := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have hav : (0 : ℤ) < (a v : ℤ) := by
      exact_mod_cast Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 w573381)
  have hle : (a v : ℤ) * (f v.1.1 * (p : ℤ) ^ v.1.2) ≤ Finsupp.weight (w629505 p f) a := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    have := Finset.single_le_sum (f := fun w => a w • w629505 p f w)
      (fun w _ => nsmul_nonneg (mul_nonneg (hf _) (pow_nonneg (by positivity) _)) _) w573381
    simpa [nsmul_eq_mul, w629505] using this
  by_contra w713276
  have hf' : 0 < f v.1.1 := lt_of_le_of_ne (hf _) (Ne.symm w713276)
  have := mul_pos hav (mul_pos hf' hp)
  linarith

private theorem w393215 [Fact p.Prime] (f : ι → ℤ) (l : ι) (m : ℕ) :
    w548559.w265716 (w548559.w178168 K (w629505 (dep := dep) p f)) (f l) m (w317477 p dep K l) := by
  intro j _
  by_cases hj : j < dep l
  · have h : (w317477 p dep K l).coeff j = X (⟨(l, j), hj⟩ : v973332 dep) := dite_eq_left hj
    rw [h]
    exact w548559.w901833 (R := K) (w629505 p f) _
  · have h0 : (w317477 p dep K l).coeff j = 0 := by simp [w317477, hj]
    rw [h0]
    exact zero_mem _

private theorem w369045 [Fact p.Prime] (f : ι → ℤ) (c : WittVector p K) (m : ℕ) :
    w548559.w265716 (w548559.w178168 K (w629505 (dep := dep) p f)) 0 m (WittVector.map (C : K →+* v129527 K dep)
        c) := by
  intro j _
  rw [WittVector.map_coeff, zero_mul]
  exact w548559.w789809 _ _

private theorem w093000 [Fact p.Prime] {x : WittVector p (v129527 K dep)} {f : ι → ℤ} {γ :
    ℤ} {m : ℕ}
    (h₁ : w548559.w265716 (w548559.w178168 K (w629505 p f)) γ m x)
    {γ' : ℤ} (h₂ : w548559.w265716 (w548559.w178168 K (w629505 p (-f))) γ' m x) (hγ : γ' = -γ) {j : ℕ} (hj :
        j ≤ m)
    {a : v174850 dep} (ha : a ∈ (x.coeff j).support) :
    Finsupp.weight (w629505 p f) a = γ * (p : ℤ) ^ j := by
  subst hγ
  have e₁ := w548559.w731466.1 (h₁ j hj) a ha
  have e₂ := w548559.w731466.1 (h₂ j hj) a ha
  rw [w824308] at e₂
  linarith

private theorem w148803 [Fact p.Prime] {S : Type} [CommRing S] {Φ : w548559.w560912 S} {s : ℤ} {m : ℕ}
    {y : WittVector p S} (hy : w548559.w265716 Φ s m y) (n : ℕ) :
    w548559.w265716 Φ (s * ((n - 1 : ℕ) : ℤ)) m (w229949 p n y) := by
  have ht : w548559.w265716 Φ s m (WittVector.teichmuller p (y.coeff 0)) :=
    w548559.w265716.w742607 (by simpa using hy 0 (Nat.zero_le m))
  have w573381 : w548559.w265716 Φ s m (-(y - WittVector.teichmuller p (y.coeff 0))) := by
    rw [neg_sub, sub_eq_add_neg]
    exact ht.add hy.v480196
  unfold w229949
  refine w548559.w265716.v078602 fun i hi => ((ht.pow _).mul (w573381.pow _)).v712382 ?_
  have hi' : i < n := Finset.mem_range.1 hi
  have e : ((n - 1 : ℕ) : ℤ) = ((n - 1 - i : ℕ) : ℤ) + (i : ℤ) := by
    rw [← Nat.cast_add]
    congr 1
    omega
  rw [e]
  ring

private theorem w954625 [Fact p.Prime] {n : ℕ} {β : Type} [Fintype β] (c : β → WittVector p K)
    (l : β → ι) (f : ι → ℤ) {γ : ℤ} (hf : ∀ b, f (l b) = γ) (m : ℕ) :
    w548559.w265716 (w548559.w178168 K (w629505 p f)) γ m
      (∑ b, WittVector.map (C : K →+* v129527 K fun _ : ι => n) (c b) * w317477 p (fun _ : ι => n) K (l b)) :=
  w548559.w265716.v078602 fun b _ =>
    ((w369045 f (c b) m).mul (w393215 f (l b) m)).v712382 (by
        rw [hf, zero_add])

theorem w871350 : w772955 := by
  intro p _ K _ ι n β _ c l j hj a ha
  constructor
  · intro v w573381
    classical
    let g : ι → ℤ := fun i => if i ∈ Set.range l then 0 else 1
    have hg : ∀ i, 0 ≤ g i := fun i => by dsimp only [g]; split_ifs <;> norm_num
    have h := w954625 (K := K) (n := n) c l g (γ := 0) (fun b => if_pos ⟨b, rfl⟩) j j le_rfl
    have hw := w548559.w731466.1 h a ha
    rw [zero_mul] at hw
    have h0 := w530725 hg hw w573381
    by_contra hn
    simp only [g, if_neg hn] at h0
    exact one_ne_zero h0
  · have h₁ := w954625 (K := K) (n := n) c l 1 (γ := 1) (fun _ => rfl) j
    have h₂ := w954625 (K := K) (n := n) c l (-1) (γ := -1) (fun _ => rfl) j
    have hw := w093000 h₁ h₂ rfl le_rfl ha
    rw [w264191, hw]
    push_cast
    ring

private theorem w804689 [Fact p.Prime] {K : Type} [Field K] (m N : ℕ) (i : Fin N) (f : Fin (N +
    1) → ℤ) :
    w548559.w265716 (w548559.w178168 K (w629505 p f)) (f 0 * m + f i.succ) m (w357467 p K m N i) :=
  ((w148803 (w393215 (K := K) (dep := fun _ : Fin (N + 1) => m + 1) f 0 m) (m +
      1)).mul
    (w393215 f i.succ m)).v712382 (by simp)

theorem w584595 : w348946 := by
  intro p _ K _ _ m N i j hj a ha
  have key : ∀ l : Fin (N + 1), (w731930 p a l : ℤ) =
      ((if (0 : Fin (N + 1)) ∈ ({l} : Finset (Fin (N + 1))) then 1 else 0) * m +
        (if i.succ ∈ ({l} : Finset (Fin (N + 1))) then 1 else 0)) * (p : ℤ) ^ j := by
    intro l
    have h₁ := w804689 (p := p) (K := K) m N i fun k => if k ∈ ({l} : Finset (Fin (N +
        1))) then 1 else 0
    have h₂ := w804689 (p := p) (K := K) m N i
      (-fun k => if k ∈ ({l} : Finset (Fin (N + 1))) then 1 else 0)
    have hw := w093000 h₁ h₂ (by simp only [Pi.neg_apply]; ring) (Nat.lt_succ_iff.1 hj) ha
    rw [w209810, Finset.sum_singleton] at hw
    exact hw
  have h0 : (0 : Fin (N + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
  refine ⟨?_, ?_, fun k hk => ?_⟩
  · have h := key 0
    simp only [Finset.mem_singleton, ↓reduceIte, if_neg h0.symm, one_mul, add_zero] at h
    exact_mod_cast h
  · have h := key i.succ
    simp only [Finset.mem_singleton, ↓reduceIte, if_neg h0, zero_mul, zero_add, one_mul] at h
    exact_mod_cast h
  · have h := key k.succ
    have h1 : (0 : Fin (N + 1)) ≠ k.succ := (Fin.succ_ne_zero k).symm
    have h2 : i.succ ≠ k.succ := fun e => hk (Fin.succ_inj.1 e).symm
    simp only [Finset.mem_singleton, if_neg h1, if_neg h2, zero_mul, add_zero] at h
    exact_mod_cast h

private theorem w745655 [Fact p.Prime] {n N : ℕ} (c : Fin N → WittVector p K) (u e : ι) (y :
    Fin N → ι)
    (f : ι → ℤ) (hf : ∀ k, f u = f e + f (y k)) (m : ℕ) :
    w548559.w265716 (w548559.w178168 K (w629505 p f)) (f u) m
      (w317477 p (fun _ : ι => n) K u - w317477 p (fun _ : ι => n) K e *
        ∑ k, WittVector.map (C : K →+* v129527 K fun _ : ι => n) (c k) * w317477 p (fun _ : ι => n) K (y
            k)) := by
  rw [sub_eq_add_neg]
  exact (w393215 f u m).add (w548559.w265716.v480196 (((w393215 f e m).mul
    (w954625 (n := n) c y f (γ := f u - f e) (fun k => by linarith [hf k]) m)).v712382 (by ring)))

theorem w382911 : w970549 := by
  intro p _ K _ ι _ n N c u e y w219420 hy hinj j hj a ha
  have key : ∀ T : Finset ι, (∀ k, (if u ∈ T then (1 : ℤ) else 0) =
      (if e ∈ T then 1 else 0) + (if y k ∈ T then 1 else 0)) →
      ∑ l ∈ T, (w731930 p a l : ℤ) = (if u ∈ T then 1 else 0) * (p : ℤ) ^ j := by
    intro T hT
    have h₁ := w745655 (n := n) c u e y (fun l => if l ∈ T then (1 : ℤ) else 0) hT j
    have h₂ := w745655 (n := n) c u e y (-fun l => if l ∈ T then (1 : ℤ) else 0)
      (fun k => by simp only [Pi.neg_apply]; rw [hT k]; ring) j
    rw [← w209810]
    exact w093000 h₁ h₂ rfl le_rfl ha
  have hu : u ∉ Finset.univ.image y := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun k => (hy k).1
  refine ⟨fun v w573381 => ?_, ?_, ?_⟩
  · let A : Finset ι := insert u (insert e (Finset.univ.image y))
    let g : ι → ℤ := fun l => if l ∈ A then 0 else 1
    have hg : ∀ l, 0 ≤ g l := fun l => by dsimp only [g]; split_ifs <;> norm_num
    have hyA : ∀ k, y k ∈ A := fun k =>
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
          (Finset.mem_univ _)))
    have w598513 : u ∈ A := Finset.mem_insert_self _ _
    have w703266 : e ∈ A := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have h := w745655 (n := n) c u e y g
      (fun k => by simp only [g, if_pos w598513, if_pos w703266, if_pos (hyA k), add_zero]) j j le_rfl
    have hw := w548559.w731466.1 h a ha
    simp only [g, if_pos w598513, zero_mul] at hw
    have h0 := w530725 hg hw w573381
    by_cases hA : v.1.1 ∈ A
    · simpa [A, Finset.mem_insert, Finset.mem_image, or_assoc] using hA
    · simp only [g, if_neg hA] at h0
      exact absurd h0 one_ne_zero
  · have h := key {u, e} (fun k => by
      rw [if_pos (Finset.mem_insert_self _ _), if_pos (Finset.mem_insert_of_mem
          (Finset.mem_singleton_self _)),
        if_neg (by simp [(hy k).1, (hy k).2])]
      ring)
    rw [Finset.sum_pair w219420, if_pos (Finset.mem_insert_self _ _), one_mul] at h
    exact_mod_cast h
  · have he : e ∉ insert u (Finset.univ.image y) := by
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
      exact ⟨w219420.symm, fun k => (hy k).2⟩
    have h := key (insert u (Finset.univ.image y)) (fun k => by
      rw [if_pos (Finset.mem_insert_self _ _), if_neg he,
        if_pos (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))]
      ring)
    rw [Finset.sum_insert hu, Finset.sum_image (fun a _ b _ hab => hinj hab), if_pos
        (Finset.mem_insert_self _ _),
      one_mul] at h
    exact_mod_cast h

end w403962.w560503
