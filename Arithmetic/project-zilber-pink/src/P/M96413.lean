import Mathlib
import P.M20025
import P.M76668
import P.M70275

set_option autoImplicit false
noncomputable section
namespace w581521.w873567
open MvPolynomial Classical
open w209888 (w212964 w816164)
open W (w289150 w053045 v778588 v592540 v426578 v441415 v200799 w134706 w381933 v413262)

section w579441
variable {D : w063846}

theorem w498149 {ι : Type} (Γ : Subgroup (w473129 D.n)) {k : ℕ} (s : Finset ι) (c : ι → ℂ)
    (g : ι → w295602 D.n ℝ → ℂ) (hg : ∀ i, w212964 D Γ k (g i)) : w212964 D Γ k (fun y => ∑ i ∈ s, c i * g i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact w508809 Γ k
  | @insert a s ha ih =>
    have e : (fun y => ∑ i ∈ insert a s, c i * g i y) = c a • g a + fun y => ∑ i ∈ s, c i * g i y := by
      funext y; simp [Finset.sum_insert ha]
    rw [e]; exact w114187 Γ (w782807 Γ _ (hg a)) ih

theorem w569600 {ι : Type} [Fintype ι] {P : MvPolynomial ι ℂ} {n : ℕ} (hP : P.IsHomogeneous n) (t : ℂ)
    (v : ι → ℂ) : eval (fun i => t * v i) P = t ^ n * eval v P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have w795580 : ∑ i, e i = n := by
    have := hP (mem_support_iff.1 he)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, w795580]
  ring

def w755571 (s : w295602 D.n ℝ → w771072 D → ℂ) (β : Fin (v426578 D) → w295602 D.n ℂ) (y : w295602 D.n ℝ) : Matrix (w771072 D) (w771072 D) ℂ :=
  Matrix.of fun j => (Fin.cons (s y j) fun a => v592540 D (β a) (s · j) y : w771072 D → ℂ)

theorem w404549 (s : w295602 D.n ℝ → w771072 D → ℂ) (β : Fin (v426578 D) → w295602 D.n ℂ) (i : w771072 D) (k : ℕ) (f : w295602 D.n ℝ → ℂ)
    (y : w295602 D.n ℝ) : w059037 β s i k f y = ((w755571 s β y).updateRow i (Fin.cons (k * f y) fun a => v592540 D (β a) f y)).det :=
  rfl

theorem w795081 (s : w295602 D.n ℝ → w771072 D → ℂ) (β : Fin (v426578 D) → w295602 D.n ℂ) (i : w771072 D) (y : w295602 D.n ℝ) :
    w059037 β s i 1 (s · i) y = v778588 D β s y := by
  rw [w404549]
  have : (Fin.cons (((1 : ℕ) : ℂ) * s y i) fun a => v592540 D (β a) (s · i) y : w771072 D → ℂ) = w755571 s β y i := by
    simp only [Nat.cast_one, one_mul]; rfl
  rw [this, Matrix.updateRow_eq_self]; rfl

theorem w948361 (s : w295602 D.n ℝ → w771072 D → ℂ) (β : Fin (v426578 D) → w295602 D.n ℂ) {i l : w771072 D} (hl : l ≠ i)
    (y : w295602 D.n ℝ) : w059037 β s i 1 (s · l) y = 0 := by
  rw [w404549]
  have : (Fin.cons (((1 : ℕ) : ℂ) * s y l) fun a => v592540 D (β a) (s · l) y : w771072 D → ℂ) = w755571 s β y l := by
    simp only [Nat.cast_one, one_mul]; rfl
  rw [this]; exact Matrix.det_updateRow_eq_zero hl

def w519935 (β : Fin (v426578 D) → w295602 D.n ℂ) (F : D.X × ℂ → ℂ) (p : D.X × ℂ) : w771072 D → ℂ :=
  Fin.cons (p.2 * deriv (fun u => F (p.1, u)) p.2) fun a => v592540 D (β a) (w235734 F p.2) p.1

def w610904 (s : w295602 D.n ℝ → w771072 D → ℂ) (β : Fin (v426578 D) → w295602 D.n ℂ) (h : w295602 D.n ℝ → ℂ) (d : ℕ) (i : w771072 D)
    (F : D.X × ℂ → ℂ) : D.X × ℂ → ℂ :=
  fun p => p.2 ^ d * h p.1 * ((w755571 s β p.1).updateRow i (w519935 β F p)).det

def w531309 (D : w063846) (β : Fin (v426578 D) → w295602 D.n ℂ) : Prop := ∀ a f g (c : ℂ), D.w750543 f → D.w750543 g → ∀ y ∈ D.X,
  v592540 D (β a) (f * g) y = f y * v592540 D (β a) g y + g y * v592540 D (β a) f y ∧
    ∀ u, Set.EqOn u (c • f + g) D.X → v592540 D (β a) u y = c * v592540 D (β a) f y + v592540 D (β a) g y

theorem w879068 {β : Fin (v426578 D) → w295602 D.n ℂ} (hc : w531309 D β) {f g : w295602 D.n ℝ → ℂ} (hf : D.w750543 f)
    (hg : D.w750543 g) {y : w295602 D.n ℝ} (hy : y ∈ D.X) (a : Fin (v426578 D)) (c : ℂ) (u : w295602 D.n ℝ → ℂ)
    (hu : Set.EqOn u (c • f + g) D.X) : v592540 D (β a) u y = c * v592540 D (β a) f y + v592540 D (β a) g y :=
  (hc a f g c hf hg y hy).2 u hu

theorem w924418 (v : w295602 D.n ℂ) (c : ℂ) (y : w295602 D.n ℝ) : v592540 D v (fun _ => c) y = 0 := by simp [v592540]

theorem w453349 (F G : D.X × ℂ → ℂ) (t : ℂ) : w235734 (F + G) t = w235734 F t + w235734 G t := by
  funext y; by_cases hy : y ∈ D.X <;> simp [w235734, hy]

theorem w942653 (F G : D.X × ℂ → ℂ) (t : ℂ) : w235734 (F * G) t = w235734 F t * w235734 G t := by
  funext y; by_cases hy : y ∈ D.X <;> simp [w235734, hy]

theorem w781005 (c : ℂ) (F : D.X × ℂ → ℂ) (t : ℂ) : w235734 (c • F) t = c • w235734 F t := by
  funext y; by_cases hy : y ∈ D.X <;> simp [w235734, hy]

theorem w934014 (F : D.X × ℂ → ℂ) (y : D.X) (t : ℂ) : w235734 F t y = F (y, t) := by
  simp [w235734, y.2]

theorem w323249 {F : D.X × ℂ → ℂ} (hF : w154309 D F) (y : D.X) : Differentiable ℂ (fun u => F (y, u)) := by
  obtain ⟨ι, _, e, g, -, hF⟩ := hF
  have : (fun u => F (y, u)) = fun u => ∑ i, u ^ e i * g i y := funext fun u => hF (y, u)
  rw [this]
  have h' := Differentiable.sum (u := Finset.univ) (A := fun i (u : ℂ) => u ^ e i * g i y)
    fun i _ => ((differentiable_pow (e i) : Differentiable ℂ fun u : ℂ => u ^ e i)).mul_const (g i y)
  convert h' using 1
  funext u; simp [Finset.sum_apply]

theorem w961576 {F : D.X × ℂ → ℂ} (hF : w154309 D F) (t : ℂ) : D.w750543 (w235734 F t) := (w153888 hF t).1

variable (s : w295602 D.n ℝ → w771072 D → ℂ) {β : Fin (v426578 D) → w295602 D.n ℂ} (h : w295602 D.n ℝ → ℂ) (d : ℕ)

theorem w490950 (hc : w531309 D β) {F G : D.X × ℂ → ℂ} (hF : w154309 D F) (hG : w154309 D G) (i : w771072 D) :
    w610904 s β h d i (F + G) = w610904 s β h d i F + w610904 s β h d i G := by
  funext ⟨y, t⟩
  have w573381 : w519935 β (F + G) (y, t) = w519935 β F (y, t) + w519935 β G (y, t) := by
    funext j
    refine Fin.cases ?_ (fun a => ?_) j
    · simp only [w519935, Fin.cons_zero, Pi.add_apply]
      first
        | rw [deriv_fun_add ((w323249 hF y) _) ((w323249 hG y) _)]
        | rw [show (fun u => (F + G) (y, u)) = fun u => F (y, u) + G (y, u) from rfl,
            deriv_fun_add ((w323249 hF y) _) ((w323249 hG y) _)]
      ring
    · simp only [w519935, Fin.cons_succ, Pi.add_apply]
      have := w879068 hc (w961576 hF t) (w961576 hG t) y.2 a 1 (w235734 (F + G) t)
        (by intro z _; simp [w453349])
      rw [this, one_mul]
  simp only [w610904, Pi.add_apply, w573381, Matrix.det_updateRow_add]
  ring

end w579441

section w700771
variable {D : w063846} {M w : ℕ} (s : w295602 D.n ℝ → w771072 D → ℂ) {β : Fin (v426578 D) → w295602 D.n ℂ} (h : w295602 D.n ℝ → ℂ) (d : ℕ)

theorem w124843 (hc : w531309 D β) {F : D.X × ℂ → ℂ} (hF : w154309 D F) (c : ℂ) (i : w771072 D) :
    w610904 s β h d i (c • F) = c • w610904 s β h d i F := by
  funext ⟨y, t⟩
  have w573381 : w519935 β (c • F) (y, t) = c • w519935 β F (y, t) := by
    funext j
    refine Fin.cases ?_ (fun a => ?_) j
    · simp only [w519935, Fin.cons_zero, Pi.smul_apply, smul_eq_mul]
      first
        | rw [deriv_const_mul c ((w323249 hF y) _)]
        | rw [show (fun u => (c • F) (y, u)) = fun u => c * F (y, u) from rfl,
            deriv_const_mul c ((w323249 hF y) _)]
      ring
    · simp only [w519935, Fin.cons_succ, Pi.smul_apply, smul_eq_mul]
      have := w879068 hc (w961576 hF t) (w558685 (D := D) 0) y.2 a c (w235734 (c • F) t)
        (by intro z _; simp [w781005])
      rw [this]; simp [w924418]
  simp only [w610904, Pi.smul_apply, w573381, Matrix.det_updateRow_smul, smul_eq_mul]
  ring

theorem w617144 (hc : w531309 D β) {F G : D.X × ℂ → ℂ} (hF : w154309 D F) (hG : w154309 D G) (i : w771072 D) :
    w610904 s β h d i (F * G) = F * w610904 s β h d i G + G * w610904 s β h d i F := by
  funext ⟨y, t⟩
  have w573381 : w519935 β (F * G) (y, t) = F (y, t) • w519935 β G (y, t) + G (y, t) • w519935 β F (y, t) := by
    funext j
    refine Fin.cases ?_ (fun a => ?_) j
    · simp only [w519935, Fin.cons_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      first
        | rw [deriv_fun_mul ((w323249 hF y) _) ((w323249 hG y) _)]
        | rw [show (fun u => (F * G) (y, u)) = fun u => F (y, u) * G (y, u) from rfl,
            deriv_fun_mul ((w323249 hF y) _) ((w323249 hG y) _)]
      ring
    · simp only [w519935, Fin.cons_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [w942653, (hc a _ _ 0 (w961576 hF t) (w961576 hG t) y y.2).1, w934014, w934014]
  simp only [w610904, Pi.add_apply, Pi.mul_apply, w573381, Matrix.det_updateRow_add, Matrix.det_updateRow_smul]
  ring

theorem w549406 (hc : w531309 D β) (c : ℂ) (i : w771072 D) : w610904 s β h d i (fun _ => c) = 0 := by
  funext ⟨y, t⟩
  have w573381 : w519935 β (fun _ => c) (y, t) = 0 := by
    funext j
    refine Fin.cases ?_ (fun a => ?_) j
    · simp [w519935]
    · simp only [w519935, Fin.cons_succ, Pi.zero_apply]
      have := w879068 hc (w558685 (D := D) 0) (w558685 (D := D) c) y.2 a 0
        (w235734 (fun _ => c) t) (by intro z hz; simp [w235734, hz])
      rw [this]; simp [w924418]
  simp only [w610904, w573381, Pi.zero_apply]
  rw [Matrix.det_eq_zero_of_row_eq_zero i (fun j => by simp), mul_zero]

theorem w325488 (hc : w531309 D β) {k : ℕ} {g : w295602 D.n ℝ → ℂ} (hg : D.w750543 g) (i : w771072 D) :
    w610904 s β h d i (hat D k g) = hat D (k + d) (fun y => h y * w059037 β s i k g y) := by
  funext ⟨y, t⟩
  have w573381 : w519935 β (hat D k g) (y, t) = t ^ k • (Fin.cons (k * g y) fun a => v592540 D (β a) g y : w771072 D → ℂ) := by
    funext j
    refine Fin.cases ?_ (fun a => ?_) j
    · simp only [w519935, Fin.cons_zero, Pi.smul_apply, smul_eq_mul, hat]
      rw [deriv_mul_const ((differentiable_pow k : Differentiable ℂ fun u : ℂ => u ^ k) t), deriv_pow_field]
      rcases k with _ | k
      · simp
      · simp only [Nat.add_sub_cancel, pow_succ, Nat.cast_add, Nat.cast_one]; ring
    · simp only [w519935, Fin.cons_succ, Pi.smul_apply, smul_eq_mul]
      have := w879068 hc hg (w558685 (D := D) 0) y.2 a (t ^ k) (w235734 (hat D k g) t)
        (by intro z hz; simp [w235734, hz, hat])
      rw [this]; simp [w924418]
  simp only [w610904, w573381, Matrix.det_updateRow_smul, hat, w404549]
  ring

theorem w122805 (hc : w531309 D β) (i : w771072 D)
    (w365541 : ∀ k f, D.w387038 M (w * k) f → D.w387038 M (w * (k + d)) (fun y => h y * w059037 β s i k f y))
    {F : D.X × ℂ → ℂ} (hF : F ∈ w682062 D M w) : w610904 s β h d i F ∈ w682062 D M w := by
  unfold w682062 at hF
  induction hF using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨k, f, hf, rfl⟩ := hx
    rw [w325488 s h d hc hf.1.1]
    exact w439315 (w365541 k f hf)
  | algebraMap c =>
    have e : algebraMap ℂ (D.X × ℂ → ℂ) c = fun _ => c := by funext _; simp
    rw [e, w549406 s h d hc]
    exact zero_mem _
  | add x y hx hy ihx ihy =>
    rw [w490950 s h d hc (w488258 hx) (w488258 hy)]; exact add_mem ihx ihy
  | mul x y hx hy ihx ihy =>
    rw [w617144 s h d hc (w488258 hx) (w488258 hy)]
    exact add_mem (mul_mem hx ihy) (mul_mem hy ihx)

def w175494 (hc : w531309 D β) (i : w771072 D)
    (w365541 : ∀ k f, D.w387038 M (w * k) f → D.w387038 M (w * (k + d)) (fun y => h y * w059037 β s i k f y)) :
    Derivation ℂ (w682062 D M w) (w682062 D M w) :=
  Derivation.mk'
    { toFun := fun r => ⟨w610904 s β h d i r.1, w122805 s h d hc i w365541 r.2⟩
      map_add' := fun a b => Subtype.ext (w490950 s h d hc (w488258 a.2) (w488258 b.2) i)
      map_smul' := fun c a => Subtype.ext (w124843 s h d hc (w488258 a.2) c i) }
    fun a b => Subtype.ext (w617144 s h d hc (w488258 a.2) (w488258 b.2) i)

theorem w841644 (hc : w531309 D β) (i : w771072 D)
    (w365541 : ∀ k f, D.w387038 M (w * k) f → D.w387038 M (w * (k + d)) (fun y => h y * w059037 β s i k f y)) (r : w682062 D M w) :
    (w175494 s h d hc i w365541 r).1 = w610904 s β h d i r.1 := rfl

theorem w726507 {σ : Type} (x : σ → w682062 D M w) (P : MvPolynomial σ ℂ) (p : D.X × ℂ) :
    (aeval x P : w682062 D M w).1 p = eval (fun j => (x j).1 p) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [MvPolynomial.aeval_C]
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P j hP => simp [hP]

end w700771

variable (S : w911996)

theorem w318405 (h5 : F.w311857) (hB : w630782)
    (hint : ∀ (D : w063846) Γ M w Ξ Y s 𝔇 β h, w151962 S D Γ M w Ξ Y s 𝔇 β h → ∀ x : w771072 D → w682062 D M w,
      (∀ i, (x i).1 = hat D 1 (s · i)) → ∀ r, w779882 x ⊤ r) : w290664 S := by
  intro D Γ M w Ξ Y s 𝔇 β h hch
  have w374706 := hch
  obtain ⟨⟨r, Δ, z, -, w246726, -, w003287⟩, ⟨hbs, ⟨m, w371883, hm⟩, hWr⟩, ⟨⟨-, -, w333589, w769548⟩, -, -, w943557, b, hb, -⟩⟩ := hch
  obtain ⟨⟨A, -, hsA⟩, -, -, hhom, w387121, w713276, -⟩ := w003287
  have hM3 : D.w499190 M ≤ D.w499190 3 := w333589.trans w769548
  set T := 𝔇.totalDegree with hT
  set d := T - 1 with hd
  have T1 : T = d + 1 := by
    rcases Nat.eq_zero_or_pos T with h0 | h0
    · rw [h0, mul_zero] at hm; simp at hm
    · omega
  have w874173 : ∀ j, w212964 D (D.w499190 3) w (s · j) := by
    intro j
    have e : (s · j) = fun y => ∑ i, ((A j i : ℤ) : ℂ) * z y i := by
      funext y; rw [hsA y]; simp [Matrix.mulVec, dotProduct]
    rw [e]; exact w498149 (D.w499190 3) Finset.univ (fun i => ((A j i : ℤ) : ℂ)) (fun i y => z y i) w246726.w357546
  have w331345 : w212964 D (D.w499190 3) m h := w371883
  have hw : ∀ k, m + (w * (k + v426578 D) + 1) = w * (k + d) := by
    intro k; rw [T1] at hm; simp only [mul_add, mul_one] at hm ⊢; first | omega | linarith
  have w365541 : ∀ (Γ' : Subgroup (w473129 D.n)), Γ' ≤ D.w499190 3 → ∀ i k f, w212964 D Γ' (w * k) f →
      w212964 D Γ' (w * (k + d)) (fun y => h y * w059037 β s i k f y) := by
    intro Γ' w994983 i k f hf
    rw [← hw k]
    exact w140307 Γ' (w210126 _ w994983 w331345)
      ((hB D β hbs).2 Γ' w994983 w k s f i (fun j => w210126 _ w994983 (w874173 j)) hf)
  have hc : w531309 D β := fun a f g c hf hg => ((hB D β hbs).1 a f g c hf hg).2
  let x : w771072 D → w682062 D M w := fun i => ⟨hat D 1 (s · i), w439315 (by rw [mul_one]; exact w210126 _ hM3 (w874173 i))⟩
  let δ : w771072 D → Derivation ℂ (w682062 D M w) (w682062 D M w) := fun i => w175494 s h d hc i (w365541 _ hM3 i)
  have hx : ∀ j (p : D.X × ℂ), (x j).1 p = p.2 * s p.1 j := fun j p => by simp [x, hat]
  refine ⟨x, δ, fun i => ⟨rfl, fun k r hr y hy => ?_⟩, ⟨⟨w257714 (w377437 h5 D), hint D Γ M w Ξ Y s 𝔇 β h w374706 x
      fun i => rfl⟩, ⟨w027225 Γ, fun i => w091983.2 ⟨(s · i), by rw [mul_one]; exact w210126 _ w769548 (w874173 i), rfl⟩,
      fun j k a ha b hb => w425534 ha hb⟩, fun s' v w573381 h0 => w976729 s' v w573381 h0, fun i => ⟨?_, ?_, ?_⟩, ?_⟩⟩
  · obtain ⟨hfm, w227885⟩ := (w953579 hM3 k r).1 hr
    show w235734 (w610904 s β h d i r.1) 1 y = _
    rw [w227885, w325488 s h d hc hfm.1.1]
    simp [w235734, hy, hat]
  · intro k r hr
    obtain ⟨f, hf, e⟩ := w091983.1 hr
    refine w091983.2 ⟨_, w365541 Γ w769548 i k f hf, ?_⟩
    show w610904 s β h d i r.1 = _
    rw [e, w325488 s h d hc hf.1.1]
  · apply Subtype.ext
    show w610904 s β h d i (hat D 1 (s · i)) = _
    rw [w325488 s h d hc (w874173 i).1.1]
    funext ⟨y, t⟩
    rw [w726507]
    have e1 : (fun j => (x j).1 (y, t)) = fun j => t * s y j := funext fun j => hx j (y, t)
    rw [e1, w569600 hhom, hWr y y.2]
    simp only [hat, w795081]
    rw [T1]; ring
  · intro l hl
    apply Subtype.ext
    show w610904 s β h d i (hat D 1 (s · l)) = _
    rw [w325488 s h d hc (w874173 l).1.1]
    funext ⟨y, t⟩
    simp [hat, w948361 s β hl]
  · refine ⟨by rw [← T1]; exact hhom, fun h0 => ?_, fun μ => ?_⟩
    · have hb' : b ∈ D.X := w943557 (Finset.mem_coe.2 hb)
      have := congrArg (fun q : w682062 D M w => q.1 (⟨b, hb'⟩, 1)) h0
      simp only [w726507, hx, one_mul, ZeroMemClass.coe_zero, Pi.zero_apply] at this
      exact w713276 b hb this
    · exact Subalgebra.mem_toSubring.2 ((mem_integralClosure_iff ℤ ℂ).2 (w387121 μ).1)

theorem w742368 {D : w063846} {M w : ℕ} {κ : Type} [Fintype κ] {k : ℕ} (P : Polynomial (MvPolynomial κ ℂ))
    (hP : ∀ m, (P.coeff m).IsHomogeneous ((P.natDegree - m) * k)) (a : w295602 D.n ℝ → ℂ) (w128421 : w295602 D.n ℝ → κ → ℂ)
    (hrel : ∀ y ∈ D.X, P.eval₂ (eval (w128421 y)) (a y) = 0) (B : κ → w682062 D M w)
    (hB : ∀ j (p : D.X × ℂ), (B j).1 p = p.2 * w128421 p.1 j) (a' : w682062 D M w) (ha : ∀ p, a'.1 p = p.2 ^ k * a p.1) :
    P.eval₂ (aeval B : MvPolynomial κ ℂ →ₐ[ℂ] w682062 D M w).toRingHom a' = 0 := by
  apply Subtype.ext
  funext ⟨y, t⟩
  let ψ : w682062 D M w →+* ℂ := (w133477 (M := M) (w := w) y t).toRingHom
  have w000881 : ∀ r : w682062 D M w, r.1 (y, t) = ψ r := fun r => rfl
  rw [w000881, w000881 0, map_zero, Polynomial.hom_eval₂]
  have hc : ψ.comp (aeval B : MvPolynomial κ ℂ →ₐ[ℂ] w682062 D M w).toRingHom =
      eval (fun j => t * w128421 y j) := by
    refine RingHom.ext fun q => ?_
    show (aeval B q : w682062 D M w).1 (y, t) = _
    rw [w726507]
    have hBf : (fun j => (B j).1 (y, t)) = fun j => t * w128421 y j := funext fun j => hB j (y, t)
    rw [hBf]
  rw [hc, ← w000881 a', ha, Polynomial.eval₂_eq_sum_range]
  have e := hrel y y.2
  rw [Polynomial.eval₂_eq_sum_range] at e
  calc ∑ m ∈ Finset.range (P.natDegree + 1), eval (fun j => t * w128421 y j) (P.coeff m) * (t ^ k * a y) ^ m
      = t ^ (P.natDegree * k) * ∑ m ∈ Finset.range (P.natDegree + 1), eval (w128421 y) (P.coeff m) * a y ^ m := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm' : m ≤ P.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
        rw [w569600 (hP m), mul_pow, ← pow_mul]
        have : P.natDegree * k = (P.natDegree - m) * k + k * m := by
          rw [mul_comm k m, ← add_mul, Nat.sub_add_cancel hm']
        rw [this, pow_add]; ring
    _ = 0 := by rw [e, mul_zero]

theorem w710490 : ∀ (D : w063846) Γ M w Ξ Y s 𝔇 β h, w151962 S D Γ M w Ξ Y s 𝔇 β h → ∀ x : w771072 D → w682062 D M w,
    (∀ i, (x i).1 = hat D 1 (s · i)) → ∀ r, w779882 x ⊤ r := by
  intro D Γ M w Ξ Y s 𝔇 β h hch x hx0
  obtain ⟨⟨w575353, Δ, z, -, w246726, -, w003287⟩, -, ⟨⟨M0, -, w333589, w769548⟩, -⟩⟩ := hch
  obtain ⟨-, ⟨w396367, w748609, -, hdom⟩, -⟩ := w003287
  have hM3 : D.w499190 M ≤ D.w499190 3 := w333589.trans w769548
  have hx : ∀ j (p : D.X × ℂ), (x j).1 p = p.2 * s p.1 j := fun j p => by rw [hx0]; simp [hat]
  letI : Algebra (MvPolynomial (w771072 D) (⊤ : Subring ℂ)) (w682062 D M w) := (w399938 x ⊤).toAlgebra
  have hC : ∀ c : ℂ, algebraMap ℂ (w682062 D M w) c =
      algebraMap (MvPolynomial (w771072 D) (⊤ : Subring ℂ)) (w682062 D M w) (C ⟨c, Subring.mem_top c⟩) := by
    intro c; show _ = w399938 x ⊤ _; simp [w399938]
  have w690237 : ∀ c : ℂ, IsIntegral (MvPolynomial (w771072 D) (⊤ : Subring ℂ)) (algebraMap ℂ (w682062 D M w) c) := fun c => by
    rw [hC]; exact isIntegral_algebraMap
  let e : ℂ →+* (⊤ : Subring ℂ) := (RingHom.id ℂ).codRestrict ⊤ fun c => Subring.mem_top c
  have he : ∀ c, ((e c : (⊤ : Subring ℂ)) : ℂ) = c := fun c => rfl
  have w261566 : (w399938 x ⊤).comp (MvPolynomial.map e) =
      (aeval x : MvPolynomial (w771072 D) ℂ →ₐ[ℂ] w682062 D M w).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [w399938, he]
    · intro i; simp [w399938]
  let Z : Fin w575353 → w682062 D M w := fun i =>
    ⟨hat D 1 (z · i), w439315 (by rw [mul_one]; exact w210126 _ hM3 (w246726.w357546 i))⟩
  have w512847 : ∀ j (p : D.X × ℂ), (Z j).1 p = p.2 * z p.1 j := fun j p => by simp [Z, hat]
  have w222497 : ∀ i, IsIntegral (MvPolynomial (w771072 D) (⊤ : Subring ℂ)) (Z i) := by
    intro i
    obtain ⟨Q, w544475, w261472, w669174, -⟩ := hdom i
    have e0 := w742368 Q (fun m => (w261472 m).1) (fun y => w396367 * z y i) s w669174 x hx (w396367 • Z i)
      (fun p => by simp [w512847]; try ring)
    have hI : IsIntegral (MvPolynomial (w771072 D) (⊤ : Subring ℂ)) (w396367 • Z i) := by
      refine ⟨Q.map (MvPolynomial.map e), w544475.map _, ?_⟩
      rw [Polynomial.eval₂_map,
        show algebraMap (MvPolynomial (w771072 D) (⊤ : Subring ℂ)) (w682062 D M w) = w399938 x ⊤ from rfl, w261566]
      exact e0
    have e : Z i = algebraMap ℂ (w682062 D M w) w396367⁻¹ * (w396367 • Z i) := by
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_smul, inv_mul_cancel₀ w748609, one_smul]
    rw [e]; exact (w690237 _).mul hI
  let w621237 := Algebra.adjoin (MvPolynomial (w771072 D) (⊤ : Subring ℂ)) (Set.range Z)
  haveI : Algebra.IsIntegral (MvPolynomial (w771072 D) (⊤ : Subring ℂ)) w621237 :=
    Algebra.IsIntegral.adjoin (by rintro _ ⟨i, rfl⟩; exact w222497 i)
  have w609939 : ∀ q : MvPolynomial (Fin w575353) ℂ, aeval Z q ∈ w621237 := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => rw [MvPolynomial.aeval_C, hC]; exact Subalgebra.algebraMap_mem _ _
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p j hp => rw [map_mul, MvPolynomial.aeval_X]; exact mul_mem hp (Algebra.subset_adjoin ⟨j, rfl⟩)
  have hgen : ∀ k f (hf : D.w387038 M (w * k) f),
      IsIntegral (MvPolynomial (w771072 D) (⊤ : Subring ℂ)) (⟨hat D k f, w439315 hf⟩ : w682062 D M w) := by
    intro k f hf
    obtain ⟨P, w022361, w627885, w895930⟩ := w246726.int M k f M0 hf
    have e0 := w742368 P (fun m => (w627885 m).1) f z w895930 Z w512847 ⟨hat D k f, w439315 hf⟩ (fun p => rfl)
    let φ : MvPolynomial (Fin w575353) ℂ →+* w621237 :=
      (aeval Z : MvPolynomial (Fin w575353) ℂ →ₐ[ℂ] w682062 D M w).toRingHom.codRestrict w621237 w609939
    have hI : IsIntegral w621237 (⟨hat D k f, w439315 hf⟩ : w682062 D M w) := by
      refine ⟨P.map φ, w022361.map _, ?_⟩
      rw [Polynomial.eval₂_map, show (algebraMap w621237 (w682062 D M w)).comp φ =
        (aeval Z : MvPolynomial (Fin w575353) ℂ →ₐ[ℂ] w682062 D M w).toRingHom from RingHom.ext fun q => rfl]
      exact e0
    exact isIntegral_trans _ hI
  have key : ∀ (F : D.X × ℂ → ℂ) (hF : F ∈ w682062 D M w),
      IsIntegral (MvPolynomial (w771072 D) (⊤ : Subring ℂ)) (⟨F, hF⟩ : w682062 D M w) := by
    intro F hF
    unfold w682062 at hF
    induction hF using Algebra.adjoin_induction with
    | mem u hu =>
      obtain ⟨k, f, hf, rfl⟩ := hu
      exact hgen k f hf
    | algebraMap c => exact w690237 c
    | add u v _ _ hu w573381 => exact hu.add w573381
    | mul u v _ _ hu w573381 => exact hu.mul w573381
  intro r
  exact key r.1 r.2

theorem w684105 (h5 : F.w311857) (hB : w630782) : w290664 S := w318405 S h5 hB (w710490 S)

theorem w988604 (h5 : F.w311857) : w290664 S := w684105 S h5 w759063

end w581521.w873567
