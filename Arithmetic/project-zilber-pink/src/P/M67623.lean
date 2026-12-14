import P.M14954
import P.M42193
import P.M25418
import P.M14512

set_option autoImplicit false
noncomputable section
namespace w581521.w926680.M
open Matrix w581521.L w581521.LT.A Polynomial IntermediateField w399838.W
variable {D : w063846}
theorem _root_.w399838.W.w314973 (h : w472791 D) : ∃ Z, w561525 D (K := ℂ) Z := by
  obtain ⟨J, -, E, r, A, P, cm, F, w419095, r2⟩ := h
  have t := w881442 P
  have w081994 : ∀ i j, A i j = A j i := fun i j => congrFun₂ w419095 j i
  obtain ⟨i, j, d, a⟩ : ∃ i j, i ≠ j ∧ A i j = -1 := by
    by_contra! n
    obtain ⟨w, w579066, p⟩ := P.w133764.1.pos
    refine absurd ((P.w133764.1.con {⟨0, by omega⟩} ⟨_, rfl⟩ fun i a j b => (by_contra fun d : i ≠ j => ?_ : i = j) ▸ a).ge
      (Set.mem_univ ⟨1, r2⟩)) (by simp)
    have := p.dotProduct_mulVec_pos (x := Pi.single i 1 + Pi.single j 1) fun e => by simpa [d] using congrFun e i
    simp only [star_trivial, mulVec_add, add_dotProduct, single_dotProduct, one_mul, Pi.add_apply, mulVec_single_one, col_apply,
      mul_diagonal, t.two, w081994 j i] at this
    have : A i j ≤ -2 := by have := P.w133764.1.neg i j d; have := n i j d; omega
    nlinarith [w579066 i, w579066 j]
  obtain ⟨θ, w507880, -, w742904, pl, T, T1, w074002⟩ := w031609 cm
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : w295602 D.n ℂ →+ w295602 D.n ℂ, ∀ x, Φ x = ∑ σ ∈ T, S σ x :=
    ⟨.mk' (fun x => ∑ σ ∈ T, S σ x) fun _ _ => by simp only [map_add, Finset.sum_add_distrib], fun _ => rfl⟩
  have one : ∀ σ ∈ T, ∀ x ∈ w492572 D.L P.e P.f, ∀ y ∈ w492572 D.L P.e P.f, B D.L (S σ x) (Φ y) = S σ (B D.L x y) := fun σ m x a y b => by
    rw [hΦ, map_sum, Finset.sum_eq_single_of_mem σ m fun ρ m' n => t.w067924 F (fun p => n (w074002 _ m _ m' (p θ w507880 w742904)).symm) a b, w474321]
  have w072722 := w634286 t d a (w081994 j i ▸ a)
  generalize w512847 : ![![0, P.e i, B D.L (P.e i) (P.e j)], ![P.f i, 0, P.e j], ![B D.L (P.f j) (P.f i), P.f j, 0]] = Z at w072722
  have mZ : ∀ p q, Z p q ∈ w492572 D.L P.e P.f ∧ w231743 E (Z p q) := w512847 ▸ w497225 (fun x => x ∈ w492572 D.L P.e P.f ∧ w231743 E x)
    ⟨zero_mem _, fun _ => zero_mem E⟩ ⟨w706950 i, t.w470490 i⟩ ⟨w073974 (w706950 i) (w706950 j), (t.w470490 i).w059037 (t.w470490 j)⟩ ⟨w582439 i, t.w187845 i⟩ ⟨w706950 j, t.w470490 j⟩
    ⟨w073974 (w582439 j) (w582439 i), (t.w187845 j).w059037 (t.w187845 i)⟩ ⟨w582439 j, t.w187845 j⟩
  suffices H : w561525 D fun p q => Φ (Z p q) from ⟨_, H⟩
  refine ⟨w072722.map Φ (P := (· ∈ w492572 D.L P.e P.f)) (fun p q => (mZ p q).1) fun x y a b => ⟨w073974 a b, ?_⟩, fun W w id => ?_⟩
  · show B D.L (Φ x) (Φ y) = Φ (B D.L x y)
    rw [hΦ x, map_sum, LinearMap.sum_apply, Finset.sum_congr rfl fun σ m => one σ m x a y b, hΦ]
  replace w : Φ (P.e i) ∈ W := by subst w512847; exact w
  have id' : ∀ w ∈ W, ∀ b, B D.L w b ∈ W := fun w m b => by rw [v365672]; exact neg_mem (id b w m)
  have al : ∀ σ ∈ T, ∀ k, P.e k ∈ W.comap (S σ) ∧ P.f k ∈ W.comap (S σ) := fun σ m => by
    refine w422867 t P.w133764.1 w081994 (fun w m b => ?_) (i := i) ((Submodule.smul_mem_iff _ (two_ne_zero (α := ℂ))).1 ?_)
    · rw [Submodule.mem_comap, w474321]; exact id' _ m _
    · rw [← t.v273172, Submodule.mem_comap, ← one σ m _ (w073974 (w706950 i) (w582439 i)) _ (w706950 i)]; exact id _ _ w
  refine eq_top_iff.2 fun x _ => LT.A.gen P (fun x a y _ => id' x a y) (fun ρ k => ?_) (w101330.2 fun _ => trivial)
  obtain ⟨σ, m, e⟩ := T1 ρ
  obtain h | h := (pl _ _ e).v224196 cm
  · rw [(t.w470490 k).congr h]; exact (al σ m k).1
  · rw [(t.w470490 k).conj h, (t.w470490 k).w169351 cm, t.w302158]; exact Submodule.smul_mem (W.comap (S σ)) _ (al σ m k).2
theorem _root_.w399838.W.w163380 {Z} : w561525 D (K := ℂ) Z ↔ v667774 (ad D.L ℂ · *ᵥ ·) Z ∧ ∀ M : w427199 D.n ℂ, M *ᵥ Z 0 1 = 0 →
    (∀ b w, M *ᵥ w = 0 → M *ᵥ ad D.L ℂ b *ᵥ w = 0) → M = 0 :=
  ⟨fun h => ⟨h.1, fun M a b => toLin'.map_eq_zero_iff.1 (LinearMap.ker_eq_top.1 (h.2 _ a b))⟩, fun h => ⟨h.1, fun W a b =>
    let ⟨M, e⟩ := w756468 W
    eq_top_iff.2 fun x _ => (e x).1 (by rw [h.2 M ((e _).2 a) fun c w m => (e _).2 (b c w ((e w).1 m)), zero_mulVec])⟩⟩
end w581521.w926680.M
namespace w399838.W
open w581521 w581521.w926680.M K Polynomial IntermediateField
variable {D : w063846} {R : ℕ}
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
theorem w928299 (w296653 : w879633) (b : w524132 R) (l : D.n ≤ R) (hc : ∀ i j k, |D.L.c i j k| ≤ R) :
    w671894 (A 40 R) fun p : Unit × (Fin 3 → Fin 3 → Fin D.n → ℂ) => w561525 D p.2 := by
  have := w296653.w975141 b
  have : w219439 (w975141 b) D.n 0 := ⟨l⟩
  have : ∀ i, w779472 ℂ (w975141 b) ((D.L.c i).map (Int.cast : ℤ → ℂ)) 1 := fun i => ⟨fun y => (w779472.int (E := ℂ) (c := D.L.c i y.1 y.2.1)
    (h := ⟨Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (hc _ _ _))⟩) (i := 0)).al y.2.2⟩
  simp only [w163380, w926680.M.v667774, ad]
  exact w946645 (w975141 b) 40
theorem w996265 (R : ℕ) : w779527 ((R + 1) ^ R * 2 ^ R) ≤ A 30 R := by
  simp only [w779527, v994369]
  exact N.w180749 _
theorem w184938 (w296653 : w879633) (wi : w403636) (w022064 : w210990) (fl : w663842) (li : w061500) (b : w524132 R) (l : D.n ≤ R) (hc : ∀ i j k, |D.L.c i j k| ≤ R)
    (h : w926680.w472791 D) : ∃ r ≤ A 74 R, ∃ _ : Fact r.Prime, 16 ≤ r ∧ ∃ Z, w561525 D (K := ℚ_[r]) Z ∧ ∀ i j, ‖Z i j‖ ≤ 1 := by
  obtain ⟨Z, h⟩ := w314973 h
  have : w219439 (w975141 b) D.n 0 := ⟨l⟩
  have c : v811181 ℂ (Fin 3 → Fin 3 → Fin D.n → ℂ) ≤ A 40 R := o097893 (w975141 b) _ 40
  have c0 : ∀ x, v811181 ℂ Unit ≤ x := fun x => Fintype.card_empty.trans_le x.zero_le
  have w747348 : w524132 (A 40 R) := b.trans (P.w214441 _ _)
  obtain ⟨Z, h, u⟩ := (wi _ _ _ w747348 (c0 _) c _ (w928299 w296653 b l hc) () () Z h).1
  replace u := w022064.1 _ _ _ (w747348.trans (P.w214441 2 _)) (c0 _) (c.trans (P.w214441 2 _)) () Z nofun u
  have w583709 : w524132 (A 1 (A 2 (A 40 R))) := (w747348.trans (P.w214441 _ _)).trans (P.w214441 _ _)
  have e : A 74 R = A 30 (A 1 (A 1 (A 2 (A 40 R)))) := by simp only [A, ← Function.iterate_add_apply]
  rw [e]
  generalize A 1 (A 2 (A 40 R)) = R' at u w583709
  obtain ⟨-, -, ζ, ⟨Q, q0, w087246, w105579, w358612⟩, i, e, -⟩ := fl R' (.range (v405338.e (K := ℂ) Z)) w583709 (Set.forall_mem_range.2 u)
  have d := minpoly.isIntegrallyClosed_dvd i w358612
  obtain ⟨r, _, r1, r2, ⟨φ⟩⟩ := v602423 i ((natDegree_le_of_dvd d q0).trans w087246) fun z m =>
    (li _ z ⟨Q, q0, w087246, w105579, aeval_eq_zero_of_dvd_aeval_eq_zero d m⟩).1
  replace r1 := (P.w214441 1 _).trans_lt r1
  refine ⟨r, r2.trans (w996265 _), ‹_›, (P.v224196 w583709).trans r1.le, _, (w561525.v105279 (K := ℚ⟮ζ⟯) (K' := ℂ) (Z := fun p q k =>
    ⟨Z p q k, e.ge (subset_adjoin _ _ ⟨(p, q, k, ()), rfl⟩)⟩) h).up φ, fun p q => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => w265827 ?_ r1⟩
  rw [Function.comp_apply, ← map_natCast φ, ← map_mul]
  exact (isIntegral_algebraMap_iff.1 (show IsIntegral ℤ (algebraMap _ ℂ _) by
    rw [map_mul, map_natCast]; exact (li _ _ (u (p, q, k, ()))).2.2.2.2.1)).map φ.toIntAlgHom
end w399838.W
