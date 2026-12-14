import P.M91782
import P.M08303

namespace w595962

open w242173.K Matrix Complex w439130.w611278 w277889

open private w693949 w885173 w277162 from P.M08303

variable {g M : ℕ} {O : Subring ℂ}

private theorem w224424 {σ Λ : Type} [Fintype σ] {H : Set (σ → ℂ)} {c : Λ → ℂ} {n : Λ → σ →₀ ℕ}
    (hc : ∀ l, c l ∈ O) (hn : ∀ d, ∃ s : Finset Λ, ∀ l, n l = d → l ∈ s)
    (hs : ∀ ξ ∈ H, Summable fun l => c l * w759223 (n l) ξ) :
    (fun ξ => ∑' l, c l * w759223 (n l) ξ) ∈ w652859 O H := by
  choose s hmem using hn
  have hi : ∀ d, Function.Injective fun x : {l // n l = d} => (⟨x.1, hmem d x.1 x.2⟩ : s d) :=
    fun d x y h => Subtype.ext (congrArg (fun z : s d => z.1) h)
  have : ∀ d, Fintype {l // n l = d} := fun d => @Fintype.ofFinite _ (Finite.of_injective _ (hi d))
  refine ⟨fun d => ∑ x : {l // n l = d}, c x, fun d => sum_mem fun x _ => hc x.1, fun ξ hξ => ?_⟩
  refine ((Equiv.sigmaFiberEquiv n).hasSum_iff.2 (hs ξ hξ).hasSum).sigma fun d => ?_
  convert hasSum_fintype _ using 1
  change (∑ x : {l // n l = d}, c x) * _ = _
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => by simp [x.2]

private theorem w033751 (b : w529675 (Fin g) M) (l : Fin g → ℤ) :
    ex ((fun i => 2 * (l i : ℂ) + (v749107 b).1 i) ⬝ᵥ w040329 (v749107 b).2) ^ (4 * M ^ 2) = 1 := by
  rw [ex, dotProduct, Finset.mul_sum, Complex.exp_sum, ← Finset.prod_pow]
  refine Finset.prod_eq_one fun i _ => ?_
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (b.1 i).pos.ne'
  rw [← Complex.exp_nat_mul, ← Complex.exp_int_mul_two_pi_mul_I (2 * ((2 * l i * M + (b.1 i : ℕ)) * (b.2 i : ℕ)))]
  congr 1
  simp only [v749107, w040329]
  push_cast
  field_simp
  ring

variable (hO : ∀ z : ℂ, z ^ (4 * M ^ 2) = 1 → z ∈ O)

include hO

private theorem w482529 (e : Bool) (b : w529675 (Fin g) M) (t : w414299 g) {c : ℂ}
    (hw : ∀ x : Fin g → ℂ, (∀ i, M * x i ∈ O) → c * w485562 e x t ∈ O) :
    (fun ξ => (if e then w759223 (w175881 g M) ξ else 1) *
        (c * w393588 e (w517456 M ξ).1 (if e then (w517456 M ξ).2 else 0) (v749107 b) t)) ∈
      w652859 O {ξ | w421579 (w517456 M ξ).1} := by
  let v : (Fin g → ℤ) → Fin g → ℤ := fun l i => M * l i + (b.1 i : ℕ)
  have w573381 : ∀ l i, (M : ℂ) * w356441 (v749107 b) l i = v l i := fun l i => by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (b.1 i).pos.ne'
    simp only [w356441, v749107, v]
    push_cast
    field_simp
  have w220495 : ∀ ξ l, c * w485562 e (w356441 (v749107 b) l) t *
      ex ((fun i => 2 * (l i : ℂ) + (v749107 b).1 i) ⬝ᵥ w040329 (v749107 b).2) *
        w759223 (w693949 (if e then M else 0) (v l)) ξ =
      (if e then w759223 (w175881 g M) ξ else 1) * (c * (w485562 e (w356441 (v749107 b) l) t *
        (ex (2 * (w356441 (v749107 b) l ⬝ᵥ if e then (w517456 M ξ).2 else 0)) *
          term (w517456 M ξ).1 (v749107 b) l))) := fun ξ l => by
    rw [mul_assoc, ← w277162 e b (w573381 l)]
    ring
  simp only [w393588, ← tsum_mul_left, ← w220495]
  refine w224424 (fun l => ?_) (fun d => ?_) fun ξ hξ => ?_
  · exact mul_mem (hw _ fun i => w573381 l i ▸ intCast_mem O _) (hO _ (w033751 b l))
  · obtain ⟨s, -, hl⟩ := w894985 b d.degree
    exact ⟨s, fun l e => hl l fun i => e ▸ w885173 _ (v l) i⟩
  · simp only [w220495]
    exact ((w615349 hξ.2 e _ (v749107 b) t).of_norm.mul_left _).mul_left _

private theorem w432204.w173136 (s : w432204 g M) (r : w057356 g M) (t : w414299 g) {c : ℂ}
    (hw : ∀ x : Fin g → ℂ, (∀ i, M * x i ∈ O) → c * w485562 r.isRight x t ∈ O) :
    (fun ξ => (if r.isRight then w759223 (w175881 g M) ξ else 1) * (c * s.w581994 (w517456 M ξ) r t)) ∈
      w652859 O {ξ | w421579 (w517456 M ξ).1} := by
  have h (b : w529675 (Fin g) M) : s.phase r * w855666 b ∈ O := mul_mem (hO _ (s.w033751 r))
    (hO _ (by rw [show 4 * M ^ 2 = 2 * M ^ 2 * 2 by ring, pow_mul, w864774, one_pow]))
  cases r with
  | inl b =>
    refine w544000 (mul_mem (w853150 (h (s.left b)))
      (w482529 hO false (s.left b) t hw)) fun ξ hξ => ?_
    simp only [w581994, Sum.map_inl, w071254 hξ, Pi.smul_apply, smul_eq_mul, Sum.isRight_inl, Bool.false_eq_true,
      ite_false, Pi.mul_apply]
    ring
  | inr b =>
    refine w544000 (mul_mem (w853150 (h (s.right b)))
      (w482529 hO true (s.right b) t hw)) fun ξ hξ => ?_
    simp only [w581994, Sum.map_inr, w177509 hξ, Pi.smul_apply, smul_eq_mul, Sum.isRight_inr, ite_true,
      Pi.mul_apply]
    ring

theorem w432204.w070338 (s : w432204 g M) (r : w057356 g M) (e : Bool) :
    (fun ξ => (if r.isRight then w759223 (w175881 g M) ξ else 1) *
      s.w581994 (w517456 M ξ) r (.inl (.inl e))) ∈ w652859 O {ξ | w421579 (w517456 M ξ).1} := by
  have key := s.w173136 hO r (.inl (.inl e)) (c := 1) fun _ _ => by
    simp only [w485562, one_mul]
    split_ifs
    exacts [one_mem _, zero_mem _]
  simpa only [one_mul] using key

private theorem w432204.w879707 (s : w432204 g M) (r : w057356 g M) (t : w414299 g) :
    (fun ξ => (if r.isRight then w759223 (w175881 g M) ξ else 1) *
      (M ^ 2 * s.w581994 (w517456 M ξ) r t)) ∈ w652859 O {ξ | w421579 (w517456 M ξ).1} := by
  refine s.w173136 hO r t fun x h => ?_
  rcases t with (e | j) | q <;> simp only [w485562]
  · refine mul_mem (pow_mem (natCast_mem O M) 2) ?_
    split_ifs
    exacts [one_mem _, zero_mem _]
  · split_ifs
    · rw [sq, mul_assoc]
      exact mul_mem (natCast_mem O M) (h j)
    · exact mul_mem (pow_mem (natCast_mem O M) 2) (zero_mem _)
  · rw [sq, mul_mul_mul_comm]
    exact mul_mem (h _) (h _)

theorem w432204.w835024 (s : w432204 g M) {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : ι → w057356 g M) (u : ι → w414299 g) :
    (fun ξ => w759223 (w175881 g M) ξ ^ (4 * (Finset.univ.filter fun i => (f i).isRight).card) *
      ((M ^ (8 * Fintype.card ι) : ℕ) * (of fun i j => s.w581994 (w517456 M ξ) (f i) (u j)).det ^ 4)) ∈
        w652859 O {ξ | w421579 (w517456 M ξ).1} := by
  have w557112 : (fun ξ => (of fun i j => (if (f i).isRight then w759223 (w175881 g M) ξ else 1) *
      (M ^ 2 * s.w581994 (w517456 M ξ) (f i) (u j))).det) ∈ w652859 O {ξ | w421579 (w517456 M ξ).1} :=
    w544000 (sum_mem (t := Finset.univ) fun (p : Equiv.Perm ι) _ => mul_mem
      (w853150 (intCast_mem O (Equiv.Perm.sign p)))
      (prod_mem (t := Finset.univ) fun i _ => s.w879707 hO (f (p i)) (u i))) fun ξ _ => by
        simp only [det_apply', Finset.sum_apply, Pi.mul_apply, Finset.prod_apply, of_apply]
  refine w544000 (pow_mem w557112 4) fun ξ _ => ?_
  have e : (of fun i j => (M : ℂ) ^ 2 * s.w581994 (w517456 M ξ) (f i) (u j)) =
      (M : ℂ) ^ 2 • of fun i j => s.w581994 (w517456 M ξ) (f i) (u j) := rfl
  refine (congrArg (· ^ 4) (det_mul_column _ (of fun i j => (M : ℂ) ^ 2 * s.w581994 (w517456 M ξ) (f i) (u j)))).trans ?_
  rw [e, det_smul, Finset.prod_ite, Finset.prod_const_one, Finset.prod_const]
  push_cast
  ring

end w595962
