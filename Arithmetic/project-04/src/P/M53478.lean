import P.M92971
import P.M99259
import P.M80827
set_option autoImplicit false
open MvPolynomial IntermediateField w955610 E291425 w930540
open Fintype (card)
open scoped Classical
noncomputable section

namespace w756626.K.w179746
variable {K σ κ : Type} [Field K] [Algebra w687479 K] {g : ℕ}
theorem w029846 (p q : κ → MvPolynomial σ w687479) (P : MvPolynomial κ w687479) : ∃ D Q : MvPolynomial σ w687479, ∀ (L : Type) [Field L] [Algebra w687479 L]
    (z : σ → L) (w : κ → L), (∀ l, aeval z (q l) ≠ 0 ∧ aeval z (q l) * w l = aeval z (p l)) → aeval z D ≠ 0 ∧ aeval z D * aeval w P = aeval z Q := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨1, MvPolynomial.C c, fun L _ _ z w _ => by simp⟩
  | add P P' a b =>
    obtain ⟨⟨D, Q, a⟩, D', Q', b⟩ := And.intro a b
    refine ⟨D * D', D' * Q + D * Q', fun L _ _ z w h => ?_⟩
    simp only [map_mul, map_add]
    exact ⟨mul_ne_zero (a L z w h).1 (b L z w h).1, by rw [← (a L z w h).2, ← (b L z w h).2]; ring⟩
  | mul_X P l a =>
    obtain ⟨D, Q, a⟩ := a
    refine ⟨D * q l, Q * p l, fun L _ _ z w h => ?_⟩
    simp only [map_mul, aeval_X]
    exact ⟨mul_ne_zero (a L z w h).1 (h l).1, by rw [← (a L z w h).2, ← (h l).2]; ring⟩
variable [Fintype σ]
theorem v224196 (w455305 : w316072) (c : card σ + 2 ≤ g) {P Q : MvPolynomial σ w687479} (p : v071449 g P) (q : v071449 g Q) :
    v071449 (U 1 g) (P + Q) ∧ v071449 (U 1 g) (P * Q) := by
  have := (w455305 w687479 σ (Fin 2) g (by rwa [Fintype.card_fin])).2.1 ![P, Q] (Fin.forall_fin_two.2 ⟨p, q⟩)
  rw [Fin.sum_univ_two, Fin.prod_univ_two] at this
  exact this
theorem v540313 (cmp : w720146) (c : card σ ≤ g) (w902116 : ∀ p : Ideal (MvPolynomial σ w687479), p.IsPrime → ∃ z : σ → K, w001567 w687479 z = p)
    {S : Set (σ → K)} (d : w673381 g S) {z : σ → K} (m : z ∈ S) (h : ∀ z' ∈ S, w001567 w687479 z' ≤ w001567 w687479 z → w001567 w687479 z ≤ w001567 w687479 z') :
    w020736 (U 20 g) (w001567 w687479 z) := by
  obtain ⟨p, a, b, l, e⟩ := cmp K σ Empty g (by simpa using c) S z d m
  obtain ⟨z', rfl⟩ := w902116 p a
  rw [← le_antisymm l (h z' (e z' (w997872.self z')) l)]
  exact b
theorem all (w455305 : w316072) (c : card σ ≤ g) (N : Submonoid (MvPolynomial σ w687479)) : ∃ P ∈ N, v071449 (U 2 g) P ∧ ∀ Q ∈ N, Q ≠ 0 → v071449 g Q → Q ∣ P := by
  obtain ⟨F, a, b, d, e⟩ := w361913 (g := g) (w455305 w687479 σ Empty g (by simpa using c)).2.2.2.1
    (fun i l => w907492 (Nat.zero_lt_of_lt l) (Int.cast_natCast (R := w687479) i ▸ w431187 (q := i) l)) N
  exact ⟨_, d, ((w455305 w687479 σ F (U 1 g) (by rw [Fintype.card_coe]; omega)).2.1 Subtype.val fun l =>
    v071449.mono (b l.1 l.2) (w187501 1 g)).2.mono (w018871 (b := 1) le_rfl), e⟩
variable [Fintype κ]
theorem proj (w296653 : w126738) [i : IsAlgClosed K] (c : card κ + card σ ≤ g) (R : (κ → K) → (σ → K) → Prop)
    (h : ∀ w z w' z', w943200 g (Sum.elim w z) (Sum.elim w' z') → R w z → R w' z') : w673381 (U 9 g) {w | ∃ z, R w z} :=
  fun w w' s ⟨z, r⟩ => ((w296653 K κ σ g c i).1 K w w' z s).imp fun z' e => h w z w' z' e r
theorem w373349 (cmp : w720146) (w296653 : w126738) (w641148 : w710439) (w455305 : w316072) (c : card σ + card κ ≤ g) (a : σ → K) (b : κ → K) (h : w179820 g a)
    (q : ∀ l, v005914 g a (b l)) : w179820 (U 35 g) b := by
  obtain ⟨L, _, _, _, _, _, -, w902116⟩ := w641148 w687479 K
  choose p q p1 w087246 n e using q
  let j := IsScalarTower.toAlgHom w687479 K L
  have ev : ∀ {τ : Type} (z : τ → K) (P : MvPolynomial τ w687479), aeval (j ∘ z) P = j (aeval z P) := fun z P => (comp_aeval_apply z j P).symm
  have w842588 : ∀ {τ : Type} (z : τ → K), w001567 w687479 (j ∘ z) = w001567 w687479 z := fun z => Ideal.ext fun P =>
    show aeval (j ∘ z) P = 0 ↔ aeval z P = 0 by rw [ev, map_eq_zero]
  have g1 : g + 65536 ≤ U 1 g := w648175 0 g
  have w731638 := w187501 3 g
  have w309973 := proj (K := L) (κ := κ) (σ := σ) (g := U 3 g) w296653 (by omega) (fun w z => w001567 w687479 a ≤ w001567 w687479 z ∧
      ∀ l, aeval z (q l) ≠ 0 ∧ aeval z (q l) * w l = aeval z (p l)) fun w z w' z' s r => by
    have t : ∀ P : MvPolynomial σ w687479, v071449 g P → v071449 (U 1 g) (rename Sum.inr P : MvPolynomial (κ ⊕ σ) w687479) := fun P u =>
      (u.mono (w187501 1 g)).w876644 (by omega) Sum.inr_injective
    have u : ∀ P : MvPolynomial σ w687479, v071449 g P → (aeval z P = 0 ↔ aeval z' P = 0) := fun P v => by
      simpa only [aeval_rename, Sum.elim_comp_inr] using s _ ((t P v).mono (w185369 (by omega) le_rfl))
    refine ⟨h.2.le fun P m v => (u P v).1 (r.1 m), fun l => ⟨mt (u _ (w087246 l)).2 (r.2 l).1, ?_⟩⟩
    have cc : card (κ ⊕ σ) + 2 ≤ U 1 g := by rw [Fintype.card_sum]; omega
    have := s _ ((v224196 w455305 (cc.trans (w187501 1 _)) (v224196 w455305 cc (t _ (w087246 l)) (w913296 (by omega) (.inl l))).2
      (v224196 w455305 cc (w907492 (by omega) (w431187 (q := -1) (by omega))) (t _ (p1 l))).2).1.mono (w018871 (b := 2) (w018871 (b := 1) le_rfl)))
    simp only [map_add, map_mul, aeval_rename, Sum.elim_comp_inr, aeval_X, Sum.elim_inl, Int.cast_neg, Int.cast_one, map_neg, map_one,
      neg_one_mul, add_neg_eq_zero] at this
    exact this.1 (r.2 l).2
  have hR : ∀ l, aeval (j ∘ a) (q l) ≠ 0 ∧ aeval (j ∘ a) (q l) * (j ∘ b) l = aeval (j ∘ a) (p l) := fun l => by
    rw [ev, ev]
    exact ⟨(map_ne_zero j).2 (n l), (map_mul j _ _).symm.trans (congrArg j (e l))⟩
  refine ⟨(le_add_self.trans c).trans (w187501 _ _), ?_⟩
  rw [← w842588 b]
  refine (v540313 cmp (((le_add_self.trans c).trans w731638).trans (w187501 9 _)) (w902116 κ).1 w309973 (z := j ∘ b) ⟨j ∘ a, (w842588 a).ge, hR⟩
    fun w r _ P m => ?_).mono (w018871 (b := 12) (w018871 (b := 3) le_rfl))
  obtain ⟨z, r1, r2⟩ := r
  obtain ⟨D, Q, y⟩ := w029846 p q P
  have m' : aeval b P = 0 := (w842588 b).le m
  have v : Q ∈ w001567 w687479 a := (y K a b fun l => ⟨n l, e l⟩).2.symm.trans (by rw [m', mul_zero])
  exact (mul_eq_zero.1 ((y L z w r2).2.trans (r1 v))).resolve_left (y L z w r2).1
theorem w314679 (w271994 : w955294) (w296653 : w126738) (w641148 : w710439) (w455305 : w316072) (c : card σ + card κ ≤ g) (a : σ → K) (f : κ → σ) (h : w009786 g (w001567 w687479 a)) :
    w009786 (U 20 g) (w001567 w687479 (a ∘ f)) := by
  obtain ⟨L, _, _, cl, _, _, un, -⟩ := w641148 w687479 K
  obtain ⟨e, he⟩ := v513519 (K := L) (T := {P ∈ w001567 w687479 a | P.totalDegree ≤ g}) fun _ u => u.2
  have h' : w001567 w687479 a = Ideal.span {P ∈ w001567 w687479 a | P.totalDegree ≤ g} := h
  rw [← h'] at he
  have cs : card σ ≤ g := le_self_add.trans c
  obtain ⟨N, n, b⟩ : ∃ N, card (σ → Fin (g + 1)) ≤ N ∧ N * N + N + ((g + 1) * (g + 1) + (g + 1)) ≤ U 1 g := by
    have a0 : ∀ j, w456828.Le j (w456828.T 0 (U 0 g)) g := fun _ => w456828.Le.v570375 ((w187501 0 g).trans (w456828.w433651 0 _))
    have a1 : w456828.Le 1 (w456828.T 0 (U 0 g)) (g + 1) := (a0 0).add (w456828.Le.v458496 (by omega))
    have a3 : w456828.Le 3 (w456828.T 0 (U 0 g)) ((g + 1) ^ g) := a1.pow (a0 1)
    exact ⟨(g + 1) ^ g, by rw [Fintype.card_fun, Fintype.card_fin]; exact Nat.pow_le_pow_right g.succ_pos cs,
      w839805 0 6 (((a3.mul a3).add (a3.mono (by omega))).add (((a1.mul a1).add (a1.mono (by omega))).mono (by omega)))⟩
  have nn := Nat.mul_le_mul n n
  have sq : card σ * g + 1 ≤ (g + 1) * (g + 1) := by nlinarith [Nat.mul_le_mul_right g cs]
  have g2 : U 1 g ≤ U 2 g := w185369 (by omega) le_rfl
  have w029795 := w187501 9 (U 2 g)
  have cc : card (((σ → Fin (g + 1)) × (σ → Fin (g + 1)) ⊕ κ) ⊕ σ) + card (σ → Fin (g + 1)) + 2 ≤ U 1 g := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod]; omega
  have w309973 := proj (K := L) (κ := (σ → Fin (g + 1)) × (σ → Fin (g + 1)) ⊕ κ) (σ := σ) (g := U 2 g) w296653 (by rw [Fintype.card_sum] at cc; omega)
    (fun v z => (∀ i, ∑ m, v (.inl (i, m)) * ∏ s, z s ^ (m s : ℕ) = 0) ∧ ∀ l, v (.inr l) = z (f l)) fun v z v' z' s r => by
    refine ⟨fun i => ?_, fun l => (w301269 (k := w687479) (Sum.elim v' z') (.inl (.inr l)) (.inr (f l))).1 ((s _ ((v224196 w455305 (g := U 1 g) (by omega) (w913296 (by omega) _)
      (w229669 (by omega) (w431187 (q := -1) (by omega)) (by rw [Finsupp.degree_single]; omega))).1.mono (w018871 (b := 1) le_rfl))).1
        ((w301269 (k := w687479) (Sum.elim v z) (.inl (.inr l)) (.inr (f l))).2 (r.2 l)))⟩
    have t : ∀ m : σ → Fin (g + 1), v071449 (U 1 g) (X (.inl (.inl (i, m))) * ∏ s, X (.inr s) ^ (m s : ℕ) :
        MvPolynomial (((σ → Fin (g + 1)) × (σ → Fin (g + 1)) ⊕ κ) ⊕ σ) w687479) := fun m => by
      obtain ⟨u, y, d⟩ := term (k := w687479) (Sum.inl (Sum.inl (i, m)) : ((σ → Fin (g + 1)) × (σ → Fin (g + 1)) ⊕ κ) ⊕ σ) Sum.inr m
      rw [y]
      exact w229669 (by omega) (w649945 (by omega)) (by omega)
    have := s _ (((w455305 w687479 _ (σ → Fin (g + 1)) (U 1 g) (le_self_add.trans cc)).2.1 _ t).1.mono (w018871 (b := 1) le_rfl))
    simp only [map_sum, map_mul, map_prod, map_pow, aeval_X, Sum.elim_inl, Sum.elim_inr] at this
    exact this.1 (r.1 i)
  have w := (((w271994 L κ ((σ → Fin (g + 1)) × (σ → Fin (g + 1))) (U 9 (U 2 g)) (by rw [Fintype.card_prod]; omega) cl).1 _
    (fun im => algebraMap w687479 L (e im.1 im.2)) un w309973).2 _ (Set.mem_insert _ _)).1
  have : (w001567 w687479 a).IsPrime := RingHom.ker_isPrime _
  obtain ⟨T, t1, t2⟩ := v105279 (w001567 w687479 a) f (by exact fun x => exists_congr fun z => and_congr_left' (he z)) w fun _ u => u.2
  exact (w009786.v376620 ((Ideal.ext fun P => show aeval (a ∘ f) P = 0 ↔ aeval a (rename f P) = 0 by rw [aeval_rename]).trans t1) t2).mono
    (w018871 (b := 11) (w018871 (b := 2) le_rfl))
end w179746
open w179746
theorem w592177 (cmp : w720146) (w271994 : w955294) (w296653 : w126738) (w641148 : w710439) (w455305 : w316072) : w314714 := fun K σ κ _ _ _ _ g c => by
  have cs : card σ ≤ g := le_self_add.trans c
  refine ⟨w373349 cmp w296653 w641148 w455305 c, fun I h p m => ?_, fun p hp => ⟨?_, ?_⟩, w314679 w271994 w296653 w641148 w455305 c, fun a t h u =>
    ⟨by rw [Fintype.card_option]; omega, w020736.v376620 (s := rename some '' {P ∈ w001567 w687479 a | v071449 g P})
      ((opt u).trans ((congrArg (Ideal.map (rename some)) h.2).trans (Ideal.map_span _ _)))
      (Set.forall_mem_image.2 fun P v => (v.2.mono g.le_succ).w876644 g.succ_pos (Option.some_injective σ))⟩⟩
  · obtain ⟨L, _, _, _, _, _, -, w902116⟩ := w641148 w687479 K
    obtain ⟨z, rfl⟩ := (w902116 σ).1 p m.1.1
    exact (v540313 cmp cs (w902116 σ).1 h.w309973 m.1.2 fun z' u l => m.2 ⟨RingHom.ker_isPrime _, u⟩ l).mono (w185369 (by omega) le_rfl)
  · obtain ⟨P, a, b, d⟩ := all w455305 cs p.primeCompl
    exact ⟨P, a, b, fun Q n => d Q n fun e => n (e ▸ p.zero_mem)⟩
  · obtain ⟨P, a, b, d⟩ := all w455305 cs
      { carrier := {P | P ∉ p ∧ ∃ e, P.IsHomogeneous e}
        mul_mem' := fun ⟨a, _, b⟩ ⟨c, _, d⟩ => ⟨hp.mul_notMem a c, _, b.mul d⟩
        one_mem' := ⟨(Ideal.ne_top_iff_one p).1 hp.ne_top, 0, isHomogeneous_one _ _⟩ }
    exact ⟨P, a.1, b, a.2, fun Q n u v => d Q ⟨n, v⟩ (fun e => n (e ▸ p.zero_mem)) u⟩
end w756626.K
