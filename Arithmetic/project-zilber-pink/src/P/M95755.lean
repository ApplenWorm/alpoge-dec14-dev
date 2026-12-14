import P.M69940
import P.M12100
import P.M32951

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace w399838.K.R
open MvPolynomial Matrix Function w060607 P
variable {R n : ℕ} {β σ τ : Type} [v405338 ℂ β] [Fintype σ] [Fintype τ]
instance {b : w524132 R} : w439279 w884241 (w975141 b) := w503246.w704239.w975141 b
theorem w797135 {a : σ → ℂ} {c : β} (h : w816339 ℂ n a c) (x) : w765278 n a (v405338.e (K := ℂ) c x) := by
  obtain ⟨P, s, z, t, o⟩ := h x
  obtain ⟨Q, -, rfl⟩ := lift s
  rw [w888700] at s
  obtain ⟨p, d, q, e⟩ := opt Q
  have e : ∀ t, p.eval₂ (aeval a : _ →ₐ[w340002] ℂ) t = ev (a, t) (map (algebraMap w340002 ℂ) Q) := fun t => (e ℂ a t).trans
    ((congrArg (eval₂ _ · Q) (funext (Sum.rec (fun _ => rfl) fun _ => rfl))).trans (eval_map ..).symm)
  exact ⟨p, d.trans s.1, fun l => ⟨(q l).1.trans s.1, fun m => ((q l).2 m).elim fun m' r => r ▸ s.2 m'⟩, (e _).trans z, fun r => o (by
    rw [← e, Polynomial.eval₂_eq_eval_map]; exact (congrArg _ r).trans Polynomial.eval_zero)⟩
section
variable {B C : Type} [CommRing B] [Algebra w340002 B] [CommRing C] [Algebra w340002 C] {a : σ → B} {c : B}
omit [Fintype σ]
theorem w978046 (h : w765278 n a c) (l : n ≤ R) : w765278 R a c := h.imp fun _ q => ⟨q.1.trans l, fun i => w172116 (q.2.1 i) l, q.2.2⟩
theorem w976964 {ψ : B →ₐ[w340002] C} (i : Injective ψ) : w765278 n (ψ ∘ a) (ψ c) ↔ w765278 n a c := exists_congr fun p => by
  rw [(w288109 ψ a p).1, (w288109 ψ a p).2, map_eq_zero_iff ψ i, Polynomial.map_ne_zero_iff i]
end
variable (b : w524132 R) (s : Fintype.card σ ≤ R)
include b s
theorem v807956 (w001567 : w660895) (t : Fintype.card τ ≤ R) {S : (σ → ℂ) → Prop} (h : w671894 R S) {a} (m : S a)
    (l : ∀ w, S w → ∀ P : MvPolynomial σ w340002, aeval a P = 0 → aeval w P = 0) {c : τ → ℂ} (u : ∀ x, w765278 R a (c x)) (P : MvPolynomial (σ ⊕ τ) w340002)
    (z : aeval (Sum.elim a c) P = 0) : P ∈ Ideal.span {Q | v071449 (A 21 R) Q ∧ aeval (Sum.elim a c) Q = 0} := by
  have : w219439 (w975141 b) _ 0 := ⟨s⟩
  have : w219439 (w975141 b) _ 0 := ⟨t⟩
  choose p d q e o using u
  have := (w673381.v376620 (s := w975141 b) h).comp
  have := fun x => (v921748.v376620 (s := w975141 b) (w058606 b s (d x) (q x))).comp₂ (g := fun (w : σ → ℂ) (t : ℂ) => (p x).eval₂ (aeval w : _ →ₐ[w340002] ℂ) t)
  have D : w671894 (A 12 R) fun w : Unit × (σ ⊕ τ → ℂ) => S (w.2 ∘ .inl) ∧ ∀ x, (p x).eval₂ (aeval (w.2 ∘ .inl) : _ →ₐ[w340002] ℂ) (w.2 (.inr x)) = 0 :=
    w946645 (w975141 b) 12
  obtain ⟨J, g, le, k⟩ := w029969 (Z := {w | S (w ∘ .inl) ∧ ∀ x, (p x).eval₂ (aeval (w ∘ .inl) : _ →ₐ[w340002] ℂ) (w (.inr x)) = 0}) (c := c)
    ⟨m, e⟩ (fun w y => l _ y.1) (fun w y => y.2) o
  have := (((w001567 Unit (σ ⊕ τ) _ _ () (w427540 b 12) (o097893 (w975141 b) _ 12) (o097893 (w975141 b) _ 12) D).2 J (.inr g)).2 nofun).le (k P z)
  refine w230921 (L := ℂ) (Ideal.span_mono ?_ this)
  rintro f ⟨v, y⟩
  obtain ⟨Q, y', rfl⟩ := lift y
  exact ⟨Q, ⟨w172116 y' (w617383 9 12 R).le, (aeval_map_algebraMap ℂ _ Q).symm.trans (le _ v)⟩, rfl⟩
theorem rep {S : (σ → ℂ) × ℂ → Prop} (h : w671894 R S) {P : MvPolynomial σ ℂ} (d : P.totalDegree ≤ R) (e : ∀ w, S w → w.2 = eval w.1 P) :
    ∃ Q : MvPolynomial σ w340002, v071449 (A 19 R) Q ∧ Q.support ⊆ P.support ∧ ∀ w, S w → w.2 = aeval w.1 Q := by
  classical
  have : w219439 (w975141 b) _ 0 := ⟨s⟩
  have c : w219439 (w975141 b) (Fintype.card P.support) 2 := ⟨(w919638 d).1.trans (o097893 (w975141 b) _ 2)⟩
  have := fun m x => (⟨(w919638 d).2 m x⟩ : w219439 (w975141 b) _ 0)
  have := (w673381.v376620 (s := w975141 b) h).comp
  obtain ⟨κ, u, v⟩ := (w139283 (w427540 b 2) (v534279 c.le) (j := 12) (c := fun m => P.coeff m.1)
    (S := fun κ : P.support → ℂ => ∀ w, S w → w.2 = ∑ m, κ m * ∏ x, w.1 x ^ m.1 x) (w377051 (w946645 (w975141 b) 14) (w617383 12 2 R).ge) fun w y => by
      rw [e w y, eval_eq', ← Finset.sum_coe_sort]).1
  have g : ∀ m, (∑ x : P.support, monomial x.1 (κ x)).coeff m = if o : m ∈ P.support then κ ⟨m, o⟩ else 0 := fun m => by
    simp only [coeff_sum, coeff_monomial]
    split_ifs with o
    · rw [Fintype.sum_eq_single (⟨m, o⟩ : P.support) fun x y => if_neg (mt Subtype.ext y), if_pos rfl]
    · exact Finset.sum_eq_zero fun x _ => if_neg fun y : x.1 = m => o (y ▸ x.2)
  have g' : (∑ x : P.support, monomial x.1 (κ x)).support ⊆ P.support := fun m y => by_contra fun o => mem_support_iff.1 y ((g m).trans (dif_neg o))
  obtain ⟨Q, y, z⟩ := lift (n := A 19 R) ⟨w480044 _ ((totalDegree_le_of_support_subset g').trans d), fun m => by
    rw [g]; split_ifs with o; exacts [w758391 (v (⟨m, o⟩, ())) (w617383 17 2 R).le, w031921 (v224196 (w427540 b 19))]⟩
  refine ⟨Q, y, support_map_of_injective Q (algebraMap w340002 ℂ).injective ▸ z ▸ g', fun w o => ?_⟩
  rw [u w o, ← aeval_map_algebraMap ℂ, z]
  simp [aeval_monomial, Finsupp.prod_fintype]
theorem v017346 (fl : w259524) {μ : Type} (t : Fintype.card τ ≤ R) {M : Matrix μ τ (MvPolynomial σ w340002)} (h : ∀ i j, v071449 R (M i j)) :
    Ab (A 3 R) fun _ V => ∀ L : IntermediateField ℚ ℂ, (∀ z, w123946 R z → z ∈ L) → ∀ x, (∀ i a, (((M *ᵥ x) i).coeff a).1 ∈ V ∧
      (((M *ᵥ x) i).coeff a).1 ∈ L) → ∃ y, M *ᵥ y = M *ᵥ x ∧ ∀ j a, ((y j).coeff a).1 ∈ V ∧ ((y j).coeff a).1 ∈ L := fun p hp l V v L c x u => by
  have e : M.map (map (algebraMap w340002 ℂ)) *ᵥ (map (algebraMap w340002 ℂ) ∘ x) = fun i => map (algebraMap w340002 ℂ) ((M *ᵥ x) i) :=
    funext fun i => (RingHom.map_mulVec ..).symm
  obtain ⟨y, f, g⟩ := fl σ μ τ R (M.map (map (algebraMap w340002 ℂ))) b s t (fun i j => w888700.2 (h i j)) p hp l V v _ fun i a => by rw [e, coeff_map]; exact (u i a).1
  exact w566004 V (L.toSubfield.comap (algebraMap w340002 ℂ)) (fun i j a => c _ (w174985 _ ((h i j).2 a))) (fun i a => (u i a).2) g (f.trans e)

end w399838.K.R
