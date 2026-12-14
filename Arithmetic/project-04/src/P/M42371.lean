import P.M92971
import P.M89610
import P.M51349
import P.M05099
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w399838.K.w415322.w645500
open MvPolynomial Matrix Set Function
open scoped Classical
abbrev w671894 (F : Type) [Field F] {α : Type} [v405338 F α] (R : ℕ) (S : α → Prop) : Prop := w108942 (w756626.w611093 F) R fun _ => S
variable {F : Type} [Field F] {α β σ ι : Type} [v405338 F α] [v405338 F β] {R R' d : ℕ} {S S' : α → Prop}
theorem w758391 {z : F} (l : R ≤ R') (h : w123946 R z) : w123946 R' z :=
  h.imp fun _ a => ⟨a.1, a.2.1.trans l, fun i => (a.2.2.1 i).trans (Int.ofNat_le.2 l), a.2.2.2⟩
theorem w404815 {n : ℕ} (l : n ≤ R) (p : 1 ≤ R) : w123946 R (n : F) := by
  refine ⟨Polynomial.X - Polynomial.C (n : ℤ), Polynomial.X_sub_C_ne_zero (n : ℤ), by rwa [Polynomial.natDegree_X_sub_C], fun i => ?_, by simp⟩
  rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C, abs_le]
  split_ifs <;> omega
theorem w530893 {κ : Type} [Fintype κ] (m : κ → ι →₀ ℕ) (c : Fintype.card κ ≤ R) (p : 1 ≤ R) (t : ∀ μ, (m μ).sum (fun _ e => e) ≤ R) :
    v071449 R (∑ μ, monomial (m μ) (1 : F)) := ⟨totalDegree_finsetSum_le fun μ _ => (totalDegree_monomial_le _ _).trans (t μ), fun n => by
  simp only [coeff_sum, coeff_monomial, Finset.sum_boole]
  exact w404815 ((Finset.card_filter_le _ _).trans c) p⟩
theorem w913296 (p : 1 ≤ R) (i : ι) : v071449 R (X i : MvPolynomial ι F) := by
  simpa [X] using w530893 (fun _ : Unit => Finsupp.single i 1) p p fun _ => by simpa
theorem w595830 (p : 1 ≤ R) : v071449 R (0 : MvPolynomial ι F) := by simpa using w530893 (ι := ι) Empty.elim (Nat.zero_le R) p nofun
theorem w782455 (p : 1 ≤ R) : v071449 R (1 : MvPolynomial ι F) := by simpa using w530893 (fun _ : Unit => (0 : ι →₀ ℕ)) p p fun _ => by simp
theorem w706316 (l : R ≤ R') (h : w671894 F R S) : w671894 F R' S := fun w a w' a' e => h w a w' a' fun P Q p q =>
  e P Q ⟨p.1.trans l, fun m => w758391 l (p.2 m)⟩ ⟨q.1.trans l, fun m => w758391 l (q.2 m)⟩
theorem w089952 (h : w671894 F R S) (h' : w671894 F R S') : w671894 F R fun a => S a → S' a := fun w a w' a' e u v =>
  h' w a w' a' e (u (h w' a' w a (fun P Q p q => (e P Q p q).symm) v))
theorem w981672 (h : w671894 F R S) (h' : w671894 F R S') : w671894 F R fun a => S a ∧ S' a := fun w a w' a' e => .imp (h w a w' a' e) (h' w a w' a' e)
theorem w304374 (h : w671894 F R S) (h' : w671894 F R S') : w671894 F R fun a => S a ∨ S' a := fun w a w' a' e => .imp (h w a w' a' e) (h' w a w' a' e)
theorem w604080 {ι : Sort _} {S : ι → α → Prop} (h : ∀ i, w671894 F R (S i)) : w671894 F R fun a => ∀ i, S i a := fun w a w' a' e u i => h i w a w' a' e (u i)
theorem w383385 {P Q} (p : v071449 R P) (q : v071449 R Q) {f g : α → F} (a : ∀ x, ev x P = f x) (b : ∀ x, ev x Q = g x) : w671894 F R fun x => f x = g x :=
  fun _ x _ x' e u => (a x').symm.trans (((e P Q p q).1 ((a x).trans (u.trans (b x).symm))).trans (b x'))
theorem w684191 (p : 1 ≤ R) (h : w671894 F R S) (f : β → α) {j : v405338.ι F α → v405338.ι F β} (i : Injective j) (c : ∀ b, v405338.e b ∘ j = v405338.e (f b)) :
    w671894 F R fun b => S (f b) := fun w b w' b' e => h w _ w' _ fun P Q u v => by
  have r : ∀ P, v071449 R P → v071449 R (rename j P : MvPolynomial _ F) := fun P u => ⟨(totalDegree_rename_le _ _).trans u.1, fun m => by
    by_cases z : (rename j P).coeff m = 0
    · exact z ▸ (w595830 p).2 m
    obtain ⟨n, rfl, -⟩ := coeff_rename_ne_zero j P m z
    exact (coeff_rename_mapDomain j i P n).symm ▸ u.2 n⟩
  simpa only [ev, eval_rename, c] using e _ _ (r P u) (r Q v)
theorem w868810 (w296653 : w126738 (w756626.w611093 F)) (b : w524132 R) (p : v811181 F α ≤ R) (q : v811181 F β ≤ R) {S : α × β → Prop} (h : w671894 F R S) :
    w671894 F (A 1 R) fun a => ∃ b, S (a, b) := fun w a w' a' e ⟨x, u⟩ => (w296653 α β R b p q w a w' a' e x).imp fun _ v => h _ _ _ _ v u
theorem w734748 (w296653 : w126738 (w756626.w611093 F)) (b : w524132 R) (p : v811181 F α ≤ R) (q : v811181 F β ≤ R) {S : α × β → Prop} (h : w671894 F R S) :
    w671894 F (A 1 R) fun a => ∀ b, S (a, b) := fun w a w' a' e u x => (w296653 α β R b p q w' a' w a (fun P Q p q => (e P Q p q).symm) x).elim
  fun y v => h _ _ _ _ (fun P Q p q => (v P Q p q).symm) (u y)
theorem w209539 : v811181 F (α × β) = v811181 F α + v811181 F β := Fintype.card_sum
theorem w434648 [Fintype σ] : v811181 F (σ → F) = Fintype.card σ := (Fintype.card_prod σ Unit).trans (mul_one _)
variable [Fintype σ]
theorem w431732 (p : 1 ≤ R) (j : σ) {Q} (q : v071449 R Q) {g : α × (σ → F) → F} (b : ∀ x, ev x Q = g x) : w671894 F R fun t => t.2 j = g t :=
  w383385 (α := α × (σ → F)) (P := (X (Sum.inr (j, ())) : MvPolynomial (v405338.ι F α ⊕ σ × Unit) F)) (w913296 p _) q (fun _ => by exact eval_X _) b
theorem w232557 (p : 1 ≤ R) (j : σ) : w671894 F R fun t : (α × (σ → F)) × (σ → F) => t.2 j = t.1.2 j :=
  w431732 (α := α × (σ → F)) p j (Q := (X (Sum.inl (Sum.inr (j, ()))) : MvPolynomial ((v405338.ι F α ⊕ σ × Unit) ⊕ σ × Unit) F)) (w913296 p _)
    fun _ => by exact eval_X _
theorem w049931 (c : Fintype.card (σ → Fin (d + 1)) ≤ R) (t : 1 + Fintype.card σ * d ≤ R) :
    w671894 F R fun u : ((σ → Fin (d + 1)) → F) × (σ → F) => aeval u.2 (w455305 d u.1) = 0 :=
  w383385 (w530893 (ι := ((σ → Fin (d + 1)) × Unit) ⊕ σ × Unit) (fun μ => .single (.inl (μ, ())) 1 + (ex μ).mapDomain fun i => .inr (i, ())) c
    (le_of_add_le_left t) fun μ => by
      rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, Finsupp.sum_single_index rfl,
        Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl]
      exact (add_le_add le_rfl (w222813 μ)).trans t) (w595830 (le_of_add_le_left t)) (fun x => (map_sum _ _ _).trans ((Finset.sum_congr rfl
        fun μ _ => by
          rw [eval_monomial, map_smul, aeval_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _,
            map_one, one_mul, one_mul]
          exact congrArg₂ (· * ·) ((Finsupp.prod_single_index (by exact pow_zero _)).trans (pow_one _))
            (Finsupp.prod_mapDomain_index (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _)).trans (map_sum (aeval x.2) _ _).symm)) fun _ => map_zero _
theorem small [IsAlgClosed F] (w296653 : w126738 (w756626.w611093 F)) (wt : w460388 (w756626.w611093 F)) (b : w524132 R) {S : α × (σ → F) → Prop} (h : w671894 F R S) (s : Fintype.card σ ≤ R)
    (c : v811181 F α + Fintype.card (σ → Fin (d + 1)) + Fintype.card (σ → Fin (d + 1)) ≤ R) (t : 1 + Fintype.card σ * d ≤ R) {a : α}
    (g : (σ → Fin (d + 1)) → F) {i Z v} {U : Set ((σ → Fin (d + 1)) → F)}
    (e : ∀ v, w455305 d g * w455305 d v ∈ vanishingIdeal F {x | S (a, x)} ↔ v ∈ U) (u : w901829 U i Z v ∧ ∀ c', w901829 U i Z c' → c' = v) :
    w816339 F (A 5 R) a v := by
  have p := le_of_add_le_left t
  have z := w049931 (F := F) (le_of_add_le_right c) t
  have c1 : v811181 F ((σ → Fin (d + 1)) → F) ≤ R := w434648.trans_le (le_of_add_le_right c)
  have c2 : v811181 F (α × ((σ → Fin (d + 1)) → F)) ≤ R := by rw [w209539, w434648]; exact le_of_add_le_left c
  have w915672 : v811181 F ((α × ((σ → Fin (d + 1)) → F)) × ((σ → Fin (d + 1)) → F)) ≤ R := by rwa [w209539, w209539, w434648]
  have l := fun j {x} (h : x ≤ R) => h.trans (w214441 j R)
  have h1 : w671894 F (A 1 R) fun t : (α × _) × _ => w901829 {v | w455305 d t.1.2 * w455305 d v ∈ vanishingIdeal F {x | S (t.1.1, x)}} i Z t.2 := by
    simp only [w901829, mem_setOf, mem_vanishingIdeal_iff, map_mul, mul_eq_zero]
    exact w981672 (w734748 w296653 b w915672 (w434648.trans_le s) (w089952 (w684191 p h (fun t => (t.1.1.1, t.2)) ((Sum.inl_injective.comp
      Sum.inl_injective).sumMap injective_id) fun _ => funext (by rintro (_ | _) <;> rfl)) (w304374 (w684191 p z (fun t => (t.1.1.2, t.2))
        ((Sum.inl_injective.comp Sum.inr_injective).sumMap injective_id) fun _ => funext (by rintro (_ | _) <;> rfl)) (w684191 p z
          (fun t => (t.1.2, t.2)) (Sum.inr_injective.sumMap injective_id) fun _ => funext (by rintro (_ | _) <;> rfl)))))
      (w981672 (w431732 (l 1 p) i (w782455 (l 1 p)) fun _ => map_one _) (w604080 fun j => w604080 fun _ =>
        w431732 (l 1 p) j (w595830 (l 1 p)) fun _ => map_zero _))
  have h2 := w981672 (w706316 (w214441 1 _) h1) (w734748 w296653 (l 1 b) (l 1 w915672) (l 1 c1) (w089952 (w684191 (l 1 p) h1 (fun t : (_ × _) × _ => (t.1.1, t.2))
    (Sum.inl_injective.sumMap injective_id) fun _ => funext (by rintro (_ | _) <;> rfl)) (w604080 (w232557 (l 1 p)))))
  rw [w317782] at h2
  have h3 := w868810 w296653 (l 2 b) (l 2 c2) (l 2 c1) (w684191 (l 2 p) h2 (fun t : (_ × _) × _ => ((t.1.1, t.2), t.1.2)) w580161 fun _ =>
    funext (by rintro ((_ | _) | _) <;> rfl))
  rw [w317782] at h3
  have c0 : v811181 F α ≤ R := le_of_add_le_left (le_of_add_le_left c)
  obtain rfl : {v | w455305 d g * w455305 d v ∈ vanishingIdeal F {x | S (a, x)}} = U := Set.ext e
  have r := ((wt _ _ _ (l 3 b) (l 3 c0) (l 3 c1) _ h3 () a v ⟨g, u.1, fun c' w => congrFun (u.2 c' w)⟩).2
    (((Ideal.finite_minimalPrimes_of_isNoetherianRing _ (vanishingIdeal F {x | S (a, x)})).finite_subsets.countable.biUnion
      (t := fun 𝒮 _ => {v | w901829 {v | w455305 d v ∈ sInf 𝒮} i Z v ∧ ∀ c', w901829 {v | w455305 d v ∈ sInf 𝒮} i Z c' → ∀ j, c' j = v j}) fun _ _ =>
        Set.Subsingleton.countable fun x p y q => funext (q.2 x p.1)).mono fun v ⟨g, w⟩ => mem_biUnion (sep_subset _ (w455305 d g ∉ ·)) (by
          simp only [v345744] at w; exact w))).1
  rw [w317782] at r
  exact r
def w254209 (R : ℕ) (x : F) : Prop := ∃ P : MvPolynomial (v405338.ι F (Unit × F)) F, v071449 R P ∧ ev ((), x) P = 0 ∧ ∃ t : F, ev ((), t) P ≠ 0
theorem v537254 [IsAlgClosed F] [CharZero F] (b : w524132 R) (s : Fintype.card σ ≤ R) {S : Set (σ → F)} {𝓕 : Finset (MvPolynomial σ F)}
    (p1 : ∀ x ∈ S, ∀ x', (∀ f ∈ 𝓕, aeval x f = 0 ↔ aeval x' f = 0) → x' ∈ S) (p2 : ∀ f ∈ 𝓕, f.totalDegree ≤ R) (w042049 : 𝓕.card ≤ R) :
    (vanishingIdeal F S).minimalPrimes.ncard ≤ A 4 R ∧ ∀ q ∈ insert (vanishingIdeal F S) (vanishingIdeal F S).minimalPrimes, q = w856118 q (A 4 R) ∧
      (w126738 (w756626.w611093 F) → w460388 (w756626.w611093 F) → w671894 F R (fun t : Unit × (σ → F) => t.2 ∈ S) →
        q ≤ Ideal.span {f ∈ q | f.totalDegree ≤ A 8 R ∧ ∀ m, f.coeff m = 0 ∨ w254209 (A 8 R) (f.coeff m)}) := by
  have K : ∀ x, R ≤ x → v268372 F x (ack 6 x) := fun x l σ μ ν _ _ M p q r => (w399838.w891873.w735293 F σ μ ν x M (b.trans l) p q r).1
  have c : v811181 F Unit ≤ R := (Fintype.card_eq_zero_iff.2 (inferInstanceAs (IsEmpty Empty))).trans_le (Nat.zero_le R)
  unfold w524132 at b
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ack 6 (E 5 R) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ack 6 (E 8 Y) := ⟨_, rfl⟩
  have w253539 : E 5 R ≤ Y := hY ▸ (lt_ack_right 6 _).le
  have w223984 : R ≤ Y := (w702372 le_rfl).trans w253539
  have w277002 : E 8 Y ≤ B := hB ▸ (lt_ack_right 6 _).le
  have w747348 : R ≤ B := w223984.trans ((w702372 le_rfl).trans w277002)
  have e1 : E 2 R ≤ Y := (w925064 le_rfl 3).trans w253539
  have d1 : Y + E 2 R ≤ E 1 Y := w869040 (j := 0) le_rfl e1
  obtain ⟨n, q⟩ := v784864 (S := S) (𝓕 := 𝓕) (d := R) (e := E 2 R) (N := E 6 Y) p1 p2 (by omega) (hY ▸ K (E 5 R) (w702372 le_rfl)) (hB ▸ K (E 8 Y) (w702372 w223984))
    (w320867 (w702372 le_rfl) (w320867 (j := 0) (w702372 (by omega)) s)) (v922937 (w320867 (w702372 (by omega)) (w702372 (w042049.trans w223984))) (w702372 e1)) (w702372 s) (v922937 (w925064 le_rfl 2) (w869040 (w869040 le_rfl le_rfl) (w925064 le_rfl 1)))
    (w702372 (s.trans w223984)) (w925064 (v922937 (w702372 (s.trans w223984)) d1) 6) (w869040 (v922937 le_rfl (w925064 (w320867 (w869040 d1 (w702372 (by omega))) (w702372 (s.trans w223984))) 3))
      (w702372 (by omega))) ((w925064 d1 7).trans w277002) ((w925064 (v922937 le_rfl (w925064 d1 5)) 1).trans w277002)
  have t : E 4 B ≤ A 3 R := hB ▸ (w671346 4 _).trans (ack_mono_right 6 ((w869040 le_rfl (w702372 (by omega))).trans (hY ▸ (w671346 9 _).trans
    (ack_mono_right 6 ((w869040 le_rfl (w702372 (by omega))).trans (w435526 (by omega)))))))
  have w748634 : B ≤ A 4 R := ((w702372 le_rfl).trans t).trans (w317782 1 3 R ▸ w214441 1 _)
  refine ⟨n.trans (((w925064 le_rfl 2).trans w277002).trans w748634), fun p u => ⟨((q p u).1.trans_le (w620866 le_rfl w748634)).antisymm v164742, fun w296653 wt h =>
    (w710826 (q p u).1 (v779946 _)).trans (Ideal.span_mono ?_)⟩⟩
  rintro _ ⟨v, ⟨i, Z, w⟩, rfl⟩
  obtain ⟨g, g1, g2⟩ := (q p u).2
  have k : Fintype.card (σ → Fin (B + 1)) ≤ E 2 B := by
    rw [Fintype.card_fun, Fintype.card_fin]; exact w320867 (w869040 (j := 0) le_rfl (w702372 (by omega))) (w702372 (s.trans w747348))
  have m := (w925064 (w869040 (w702372 (show 1 ≤ B by omega)) (v922937 (j := 0) (s.trans w747348) le_rfl)) 2).trans t
  have := small w296653 wt (b.trans (w214441 3 R)) (w706316 (w214441 3 R) h) (s.trans (w214441 3 R)) ((w869040 (w869040 (w702372 (c.trans w747348)) k) (w925064 k 1)).trans t) m
    (a := ()) _ (fun v => by rw [w311519 g1]; exact g2 _) w
  rw [w317782] at this
  replace m := m.trans (w317782 5 3 R ▸ w214441 5 _)
  exact ⟨w.1.1, (w060550 v).trans (le_of_add_le_right m), fun n => (w256835 v n).elim (fun ⟨μ, e⟩ => .inr (e ▸ (w895466 v μ).symm ▸ this (μ, ())))
    fun z => .inl z.2⟩

end w399838.K.w415322.w645500
