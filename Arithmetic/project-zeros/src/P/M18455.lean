module

public import P.M01645
public import P.M12765
public import P.M74183
public import Mathlib.NumberTheory.Padics.RingHoms

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v493898

open w357961 w357961.w080701 w357961.w560388 w903466

def w642616 {R κ Δ τ : Type} [CommRing R] [Fintype Δ] (e : κ × Δ → τ) (g : Matrix Δ Δ R) (X : τ → R) :
    τ → R := by
  classical
  exact fun t => if h : ∃ x, e x = t then ∑ d, g h.choose.2 d * X (e (h.choose.1, d)) else X t

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W}

namespace w275942

theorem w325629 {R κ Δ τ : Type} [CommRing R] [Fintype Δ] {e : κ × Δ → τ} (he : Function.Injective e)
    (g : Matrix Δ Δ R) (X : τ → R) (k : κ) (d : Δ) :
    w642616 e g X (e (k, d)) = ∑ d', g d d' * X (e (k, d')) := by
  have h : ∃ x, e x = e (k, d) := ⟨(k, d), rfl⟩
  have hc : h.choose = (k, d) := he h.choose_spec
  simp only [w642616]
  rw [dif_pos h, hc]

theorem w099795 {R κ Δ τ : Type} [CommRing R] [Fintype Δ] (e : κ × Δ → τ) (g : Matrix Δ Δ R)
    (X : τ → R) {t : τ} (ht : ¬∃ x, e x = t) : w642616 e g X t = X t := by
  simp only [w642616]
  rw [dif_neg ht]

theorem w931158 {R κ Δ τ : Type} [CommRing R] [Fintype Δ] {e : κ × Δ → τ} (he : Function.Injective e)
    (g h : Matrix Δ Δ R) (X : τ → R) : w642616 e (g * h) X = w642616 e g (w642616 e h X) := by
  funext t
  by_cases ht : ∃ x, e x = t
  · obtain ⟨⟨k, d⟩, rfl⟩ := ht
    simp only [w325629 he, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  · rw [w099795 e _ _ ht, w099795 e _ _ ht, w099795 e _ _ ht]

theorem w579645 {R κ Δ τ : Type} [CommRing R] [Fintype Δ] [DecidableEq Δ] {e : κ × Δ → τ}
    (he : Function.Injective e) (X : τ → R) : w642616 e (1 : Matrix Δ Δ R) X = X := by
  funext t
  by_cases ht : ∃ x, e x = t
  · obtain ⟨⟨k, d⟩, rfl⟩ := ht
    rw [w325629 he]
    simp [Matrix.one_apply]
  · exact w099795 e _ _ ht

theorem w846158 {R κ Δ τ : Type} [CommRing R] [Fintype Δ] [DecidableEq Δ] {e : κ × Δ → τ}
    (he : Function.Injective e) (α γ : Δ) (c : R) (X : τ → R) (k : κ) (d : Δ) :
    w642616 e (Matrix.transvection α γ c) X (e (k, d)) =
      if d = α then X (e (k, α)) + c * X (e (k, γ)) else X (e (k, d)) := by
  rw [w325629 he]
  split_ifs with hd
  · rw [hd]
    have h := Matrix.transvection_mul_apply_same (i := α) (j := γ) () c (Matrix.of fun d' (_ : Unit) => X (e (k, d')))
    simpa only [Matrix.mul_apply, Matrix.of_apply] using h
  · have h := Matrix.transvection_mul_apply_of_ne (i := α) (j := γ) d () hd c (Matrix.of fun d' (_ : Unit) => X (e (k, d')))
    simpa only [Matrix.mul_apply, Matrix.of_apply] using h

def w908559 {R κ Δ τ : Type} [CommRing R] [Fintype Δ] [DecidableEq Δ] {e : κ × Δ → τ}
    (he : Function.Injective e) (g h : Matrix Δ Δ R) (hgh : g * h = 1) (w922449 : h * g = 1) :
    (τ → R) ≃ (τ → R) where
  toFun := w642616 e g
  invFun := w642616 e h
  left_inv X := by
    show w642616 e h (w642616 e g X) = X
    rw [← w931158 he, w922449, w579645 he]
  right_inv X := by
    show w642616 e g (w642616 e h X) = X
    rw [← w931158 he, hgh, w579645 he]

def w005858 {R τ : Type} [CommRing R] [DecidableEq τ] {a b : τ} (hab : a ≠ b) (c : R) :
    (τ → R) ≃ (τ → R) where
  toFun x := Function.update x a (x a + c * x b)
  invFun x := Function.update x a (x a - c * x b)
  left_inv x := by
    funext j
    rcases eq_or_ne j a with rfl | hj
    · simp [Function.update_of_ne hab.symm]
    · simp [Function.update_of_ne hj]
  right_inv x := by
    funext j
    rcases eq_or_ne j a with rfl | hj
    · simp [Function.update_of_ne hab.symm]
    · simp [Function.update_of_ne hj]

theorem w181612 {n : ℕ} {κ Δ τ : Type} [Fintype Δ] [DecidableEq Δ] [Fintype τ] [DecidableEq τ]
    {e : κ × Δ → τ} (he : Function.Injective e) {g h : Matrix Δ Δ (ZMod (p ^ n))} (hgh : g * h = 1)
    (w922449 : h * g = 1) {G : w131897 → τ → ZMod (p ^ n)} (hG : w369767 G) : w369767 fun ω => w642616 e g (G ω) := by
  have h' : w369767 fun ω => w908559 he g h hgh w922449 (G ω) := hG.comp (w546029 _)
  exact h'

theorem w751991 (S : w911996 D) {n : ℕ} {κ Δ τ : Type} [Fintype Δ] [DecidableEq Δ] [Fintype τ]
    [DecidableEq τ] {e : κ × Δ → τ} (he : Function.Injective e) {A : τ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ t, w883580.w849085 n (A t)) (d : Δ → (ZMod (p ^ n))ˣ) {F : w131897 → τ → ZMod (p ^ n)} (hF : w369767 F) :
    w883580.Cone.v896483 S n A (fun ω => w642616 e (Matrix.diagonal fun i => (d i : ZMod (p ^ n))) (F ω)) =
      w883580.Cone.v896483 S n A F := by
  have hu : ∀ t, ∃ u : (ZMod (p ^ n))ˣ, ∀ X : τ → ZMod (p ^ n),
      w642616 e (Matrix.diagonal fun i => (d i : ZMod (p ^ n))) X t = u * X t := by
    intro t
    by_cases ht : ∃ x, e x = t
    · obtain ⟨⟨k, j⟩, rfl⟩ := ht
      refine ⟨d j, fun X => ?_⟩
      rw [w325629 he]
      simp [Matrix.diagonal_apply]
    · exact ⟨1, fun X => by rw [w099795 e _ _ ht]; simp⟩
  choose u hu using hu
  simp only [w883580.Cone.v896483, hu]
  exact w660159 fun t _ =>
    w883580.Cone.w865065 S (hA t) (u t) (((w834876 (E := fun α ω => F ω α)).1 hF).1 t)

theorem w644422 (S : w911996 D) {n : ℕ} {κ Δ τ : Type} [Fintype Δ] [DecidableEq Δ] [Fintype τ]
    [DecidableEq τ] {e : κ × Δ → τ} (he : Function.Injective e) {A : τ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ t, w883580.w849085 n (A t)) (w190548 : ∀ k d d', A (e (k, d)) = A (e (k, d'))) {α γ : Δ} (hαγ : α ≠ γ)
    (c : ZMod (p ^ n)) {F : w131897 → τ → ZMod (p ^ n)} (hF : w369767 F) :
    w369767 (fun ω => w642616 e (Matrix.transvection α γ c) (F ω)) ∧
      w883580.Cone.v896483 S n A (fun ω => w642616 e (Matrix.transvection α γ c) (F ω)) = w883580.Cone.v896483 S n A F := by
  set T := Matrix.transvection α γ c with hT
  suffices key : ∀ s : Finset τ, w369767 (fun ω t => if t ∈ s then w642616 e T (F ω) t else F ω t) ∧
      w883580.Cone.v896483 S n A (fun ω t => if t ∈ s then w642616 e T (F ω) t else F ω t) = w883580.Cone.v896483 S n A F by
    simpa using key Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using hF, by simp⟩
  | @insert t0 s w846707 ih =>
    obtain ⟨hU, hM⟩ := ih
    set w381933 : w131897 → τ → ZMod (p ^ n) := fun ω t => if t ∈ s then w642616 e T (F ω) t else F ω t with w796781
    by_cases hk : ∃ k, e (k, α) = t0
    · obtain ⟨k, rfl⟩ := hk
      have hα : ∀ ω, w642616 e T (F ω) (e (k, α)) = F ω (e (k, α)) + c * F ω (e (k, γ)) := fun ω => by
        rw [hT, w846158 he, if_pos rfl]
      have hγ : ∀ ω, w642616 e T (F ω) (e (k, γ)) = F ω (e (k, γ)) := fun ω => by
        rw [hT, w846158 he, if_neg hαγ.symm]
      have w713276 : e (k, α) ≠ e (k, γ) := fun h => hαγ (congrArg Prod.snd (he h))
      have w512847 : (fun ω t => if t ∈ insert (e (k, α)) s then w642616 e T (F ω) t else F ω t) =
          fun ω => Function.update (w381933 ω) (e (k, α)) (w381933 ω (e (k, α)) + c * w381933 ω (e (k, γ))) := by
        funext ω t
        by_cases w654578 : t = e (k, α)
        · subst w654578
          simp [w796781, w846707, hα, hγ]
        · simp [w796781, Function.update_of_ne w654578, Finset.mem_insert, w654578]
      have hst : ∀ m, ∀ μ ∈ v383305 p, A (e (k, α)) (m + ((0 : Fin 2) : ℕ)) μ ≤ A (e (k, γ)) m μ := by
        intro m μ _
        rw [w190548 k α γ]
        simp
      have w800729 := w883580.Cone.w682671 S hA w713276 0 hst 1 c hU
      simp only [Fin.val_zero, pow_zero, one_mul, Units.val_one] at w800729
      have hU' : w369767 fun ω => w005858 w713276 c (w381933 ω) := hU.comp (w546029 _)
      rw [w512847]
      exact ⟨hU', w800729.trans hM⟩
    · have w512847 : (fun ω t => if t ∈ insert t0 s then w642616 e T (F ω) t else F ω t) = w381933 := by
        funext ω t
        by_cases w654578 : t = t0
        · subst w654578
          have hfix : w642616 e T (F ω) t = F ω t := by
            by_cases hx : ∃ x, e x = t
            · obtain ⟨⟨k, d⟩, rfl⟩ := hx
              have hd : d ≠ α := fun hd => hk ⟨k, by rw [hd]⟩
              rw [hT, w846158 he, if_neg hd]
            · exact w099795 e _ _ hx
          simp [w796781, w846707, hfix]
        · simp [w796781, Finset.mem_insert, w654578]
      rw [w512847]
      exact ⟨hU, hM⟩

end w275942

theorem w531594 (S : w911996 D) {n : ℕ} {κ Δ τ : Type} [Fintype Δ] [DecidableEq Δ] [Fintype τ] [DecidableEq τ]
    {e : κ × Δ → τ} (he : Function.Injective e) {A : τ → ℕ → ℝ → ℝ≥0} (hA : ∀ t, w883580.w849085 n (A t))
    (w190548 : ∀ k d d', A (e (k, d)) = A (e (k, d'))) (g : (Matrix Δ Δ (ZMod (p ^ n)))ˣ)
    {F : w131897 → τ → ZMod (p ^ n)} (hF : w369767 F) :
    w883580.Cone.v896483 S n A (fun ω => w642616 e (g : Matrix Δ Δ (ZMod (p ^ n))) (F ω)) = w883580.Cone.v896483 S n A F := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · haveI : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero p)
    congr 1
    funext ω
    exact Subsingleton.elim _ _
  haveI : Fact (1 < p ^ n) := ⟨Nat.one_lt_pow hn.ne' (Fact.out : p.Prime).one_lt⟩
  haveI : IsLocalRing (ZMod (p ^ n)) :=
    IsLocalRing.of_surjective (PadicInt.toZModPow (p := p) n) (ZMod.ringHom_surjective _)
  have key := w275942.w978092 (R := ZMod (p ^ n)) (Δ := Δ)
    (fun g => ∀ G : w131897 → τ → ZMod (p ^ n), w369767 G →
      w369767 (fun ω => w642616 e g (G ω)) ∧ w883580.Cone.v896483 S n A (fun ω => w642616 e g (G ω)) = w883580.Cone.v896483 S n A G)
    (fun d G hG => ⟨w275942.w181612 he (h := Matrix.diagonal fun i => ((d i)⁻¹ : (ZMod (p ^ n))ˣ))
        (by simp [Matrix.diagonal_mul_diagonal]) (by simp [Matrix.diagonal_mul_diagonal]) hG,
      w275942.w751991 S he hA d hG⟩)
    (fun g α γ c hαγ ih G hG => by
      obtain ⟨h1, h2⟩ := ih G hG
      obtain ⟨h3, h4⟩ := w275942.w644422 S he hA w190548 hαγ c h1
      simp only [w275942.w931158 he]
      exact ⟨h3, h4.trans h2⟩) g
  exact (key F hF).2

theorem w045919 (S : w911996 D) {n : ℕ} {κ Δ : Type} [Fintype κ] [DecidableEq κ] [Fintype Δ] [DecidableEq Δ]
    {b : κ → ℕ → ℝ → ℝ≥0} (hb : ∀ k, w883580.w849085 n (b k)) (g : (Matrix Δ Δ (ZMod (p ^ n)))ˣ)
    {F : w131897 → κ × Δ → ZMod (p ^ n)} (hF : w369767 F) :
    w883580.Cone.v896483 S n (fun x : κ × Δ => b x.1) (fun ω (x : κ × Δ) => ∑ d, (g : Matrix Δ Δ (ZMod (p ^ n))) x.2 d * F ω (x.1, d)) =
      w883580.Cone.v896483 S n (fun x : κ × Δ => b x.1) F := by
  have h := w531594 S (e := (id : κ × Δ → κ × Δ)) Function.injective_id (A := fun x : κ × Δ => b x.1)
    (fun x => hb x.1) (fun _ _ _ => rfl) g hF
  have hg : ∀ X : κ × Δ → ZMod (p ^ n), w642616 (id : κ × Δ → κ × Δ) (g : Matrix Δ Δ (ZMod (p ^ n))) X =
      fun x => ∑ d, (g : Matrix Δ Δ (ZMod (p ^ n))) x.2 d * X (x.1, d) := by
    intro X
    funext x
    simpa using w275942.w325629 (e := (id : κ × Δ → κ × Δ)) Function.injective_id
      (g : Matrix Δ Δ (ZMod (p ^ n))) X x.1 x.2
  simpa only [hg] using h

end w920300.v493898
