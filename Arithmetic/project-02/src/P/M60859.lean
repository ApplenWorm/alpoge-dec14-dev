import P.M87666
import P.M49109

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w303889
open w541206 w742786
open w772194 (v506607)

def w021680 {P : Type} (S : Subalgebra ℂ (P → ℂ)) (p : P) : S →+* ℂ :=
  (Pi.evalRingHom (fun _ => ℂ) p).comp S.val.toRingHom

theorem w075865 (w357546 : w527779) {g : ℕ} {C : w569116 ℂ g} (hC : C.v225906) (i : Fin g) : v066965 C i ∈ w382262 C.ring :=
  ((w357546 g C hC).2.1 _).2 (by simp [(w357546 g C hC).1])

theorem w719150 (e : w900437) (w357546 : w527779) (du : v610620) {g : ℕ} (hg : 0 < g) {P : Type}
    (S : Subalgebra ℂ (P → ℂ)) {G : Finset ℕ} {C : P → w569116 ℂ g}
    (hC : ∀ p, (C p).v225906 ∧ (C p).v645707 ∧ (C p).w658876 = G) (hc : ∀ j w, (fun p => (C p).c j w) ∈ S) :
    ∃ (u : P → w209440 (2 * g) (4 * g - 1)) (E : S[X]) (Q : Fin g → S[X]) (N : Fin g → Fin (2 * g) → S[X]),
      (∀ i, (fun p => (u p).1 i) ∈ S) ∧ ∀ p, ∃ (φ f : (C p).ring) (a : Fin g → (C p).ring) (D : ℂ[X]),
        w486150 φ f (u p) ∧ (∀ i, w710721 φ (a i) D (v066965 (C p) i)) ∧ (∃ T, E.eval₂ (w021680 S p) T ≠ 0) ∧
        ∀ T, E.eval₂ (w021680 S p) T ≠ 0 → ((u p).F T).Separable ∧ ∀ i, (Q i).eval₂ (w021680 S p) T ≠ 0 ∧
          ∀ w ∈ w715738 φ T, (∑ j, (N i j).eval₂ (w021680 S p) T * w f ^ (j : ℕ)) / (Q i).eval₂ (w021680 S p) T =
            w (a i) / D.eval T := by
  rcases isEmpty_or_nonempty P with hP | hP
  · have hS : ∀ F : P → ℂ, F ∈ S := fun F => Subsingleton.elim 0 F ▸ S.zero_mem
    exact ⟨isEmptyElim, 0, 0, 0, fun _ => hS _, fun p => isEmptyElim p⟩
  have hk : 0 < 2 * g := by omega
  obtain ⟨u, hu₁, hu₂, -, hu⟩ := e.w551642 g (2 * g) (4 * g - 1) P S G C 0 0 hk le_rfl (by omega)
    (fun p => ⟨(hC p).1, (hC p).2.2⟩) hc (fun _ => S.zero_mem) fun _ => S.zero_mem
  obtain ⟨C₀, hV, w428092⟩ := e.family g P S G C (fun p => ⟨(hC p).1, (hC p).2.2⟩) hc
  obtain rfl : C = fun p => C₀.map (w021680 S p) := funext fun p => (w428092 p).symm
  let φ (p : P) : (C₀.map (w021680 S p)).ring := ⟨_, w084280 _ (2 * g)⟩
  let f (p : P) : (C₀.map (w021680 S p)).ring := ⟨_, w084280 _ (2 * g + 1)⟩
  have w618899 : ∀ p, w486150 (φ p) (f p) (u p) := fun p =>
    (hu p (φ p) (f p) (by simp [shift, φ]) (by simp [shift, f]) _).2 rfl
  let b : Fin (4 * g - 1) → S := fun i => ⟨_, hu₂ i⟩
  let D : S[X] := X ^ (4 * g - 1) + ∑ i, Polynomial.C (b i) * X ^ (i : ℕ)
  have hD : ∀ p, D.map (w021680 S p) = v730958 (u p).2 := fun p => by
    simp only [D, v730958, Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C]
    rfl
  have hA := fun p => e.w340082.1 g _ (hC p).1
  have hrep : ∀ i p, ∃ a, w710721 (φ p) a (D.map (w021680 S p)) (v066965 (C₀.map (w021680 S p)) i) := fun i p =>
    ((du _ g _ (φ p) (f p) _ (hA p) hk (w618899 p).1 (w618899 p).2.1).1 (w075865 w357546 (hC p).1 i).2).1 _
      (hD p ▸ (w618899 p).2.2.2)
  choose a ha using hrep
  have hunit : IsUnit ((2 * g : ℕ) : S) := by
    rw [← map_natCast (algebraMap ℂ S)]
    exact (IsUnit.mk0 _ (Nat.cast_ne_zero.2 hk.ne')).map _
  have hinj : ∀ r, (∀ p, w021680 S p r = 0) → r = 0 := fun r hr => Subtype.ext (_root_.funext hr)
  choose a₀ hmem hlift using fun i => w296703 e.w357698 hinj hV hunit D i φ (a i) (fun p => (hC p).2.1.1) (ha i)
  obtain ⟨c, -, hF⟩ := e.w832548 g (2 * g) (4 * g - 1) hk
  choose I Q N hQ using fun i => hF S C₀ _ _ (fun _ => a₀ i) hV (w084280 _ _) (w084280 _ _)
    (w887295 e.w357698 hV le_rfl) (w887295 e.w357698 hV (Nat.le_succ _)) fun _ => hmem i
  obtain ⟨E, hE⟩ := w921915 hk fun i => (⟨_, hu₁ i⟩ : S)
  refine ⟨u, E * D, fun i => Q i * D, fun i => N i ⟨0, hk⟩, hu₁, fun p => ?_⟩
  obtain ⟨hsep, w795580⟩ := (e.w474180 _ g _ (φ p) (f p) (hA p) hk (w618899 p).1 (w618899 p).2.1).2.2.2 _ (u p) (w618899 p).2.2.1
  have w745764 := fun T => hE (w021680 S p) _ (u p) T rfl (w795580 T).2.1
  refine ⟨φ p, f p, fun i => a i p, _, w618899 p, fun i => ha i p, ?_, fun T hT => ?_⟩
  · obtain ⟨T, hT, hT'⟩ := (hsep.and
      ((v730958 (u p).2).finite_setOfPred_isRoot (w714236 _).ne_zero).compl_mem_cofinite).exists
    refine ⟨T, ?_⟩
    rw [eval₂_mul, ← eval_map (p := D), hD]
    exact mul_ne_zero ((w745764 T).2 hT) hT'
  · rw [eval₂_mul, mul_ne_zero_iff, w745764] at hT
    refine ⟨hT.1, fun i => ?_⟩
    obtain ⟨-, h0, hw⟩ := hQ i (w021680 S p) (φ p) (f p) (fun _ => a i p) (u p) rfl rfl (fun _ => hlift i p) (w618899 p) T hT.1
    rw [eval₂_mul]
    refine ⟨mul_ne_zero h0 hT.2, fun w hw' => ?_⟩
    rw [← hw w hw', mul_div_mul_left _ _ h0, eval_map]

end w439130.w705092.w303889
