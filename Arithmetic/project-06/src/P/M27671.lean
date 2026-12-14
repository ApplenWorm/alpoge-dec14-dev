import P.M49271
import P.M04155

noncomputable section
namespace w439130.w906888.w487073.w451509
open NumberField Height MvPolynomial Module w351061 w439130.V w439130.V.w618655 w439130.V.w618655.Field
open w439130.V.w618655.w798481.w998252
open Fintype (card)

namespace w724341

theorem w744168 (hT : w249830) {G G' : ℕ → ℕ} (w633919 : Lift G G') (F : Type) [Field F]
    [NumberField F] (g : ℕ) : 1 + v088870 (G (G (G (G g)))) F ≤ v088870 (G' g) F := by
  obtain ⟨-, hmono, w112245, -, hmul⟩ := hT F
  have hG : w767388 G := w633919.1
  have hb : 1 ≤ G (G (G (G g))) := le_trans (by omega) (w799702 hG (G (G (G g))))
  have h1 : (1 : ℝ) ≤ v088870 (G (G (G (G g)))) F :=
    le_trans (by exact_mod_cast hb) (w112245 _)
  have h2 : ((2 : ℕ) : ℝ) * v088870 (G (G (G (G g)))) F ≤ v088870 (2 * G (G (G (G g)))) F := hmul _ 2
  have h3 : 2 * G (G (G (G g))) ≤ G' g :=
    (w745953 hG _).trans (w659456 w633919 (by norm_num : 5 ≤ 99) g)
  have h4 := hmono _ _ h3
  push_cast at h2
  linarith

end w724341

open w724341 in
theorem w226809 : w724341 := by
  intro w510243 G G' w633919 hL hR hF g P T B _ u w982678 w241891 hB hu w513829
  classical
  obtain ⟨w395131, w495136, -, -, -, -, w875132, w065240, -⟩ := hL
  have hG : w767388 G := w633919.1
  let E : w198150 := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := w982678.2.1 }
  have hx : ∀ b, w854558 g E.y (P.x b) := w982678.2.2.1
  have hT : Function.Injective T := w982678.2.1.injective.of_comp
  have hn : P.n ≤ g + 1 := by
    have h1 := Fintype.card_le_of_injective T hT
    have h2 := w982678.1
    simp only [Fintype.card_fin] at h1
    omega
  have hM : P.M ≤ g := by have := w982678.1; omega
  have hg2 : g + 2 ≤ G g := w799702 hG g
  have w504046 : G g + 2 ≤ G (G g) := w799702 hG (G g)
  have w444282 : G (G g) + 2 ≤ G (G (G g)) := w799702 hG (G (G g))
  have w359144 : G (G (G g)) + 2 ≤ G (G (G (G g))) := w799702 hG (G (G (G g)))
  have w625383 : ∀ β i, w854558 (G g) E.y (u β i) := fun β i =>
    (w495136 E g (Fin (P.M + 1))).1 P.x (u β i) hx (hu β i)
  have hu0 : ∀ β i, u β i ≠ 0 := fun β i h0 =>
    w513829 β (Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp [h0])
  choose Q hQb w307765 w146387 using fun p : B × Fin P.n => w875132 E (G g) (u p.1 p.2) (w625383 p.1 p.2)
  let ξ : Fin P.n ⊕ B × Fin P.n → P.K := Sum.elim (fun t => P.x (T t)) fun p => u p.1 p.2
  have w901032 : ∀ p, ξ ∘ v710062 p = fun o : Option (Fin P.n) => o.elim (u p.1 p.2) E.y := fun p => by
    funext o
    cases o <;> rfl
  let ρ : B × Fin P.n → MvPolynomial (Fin P.n ⊕ B × Fin P.n) ℤ := fun p => rename (v710062 p) (Q p)
  have hρ : ∀ p, aeval ξ (ρ p) = 0 := fun p => by
    simp only [ρ, aeval_rename, w901032]
    exact w307765 p
  have hN : card (Fin P.n ⊕ B × Fin P.n) ≤ G g := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    calc P.n + card B * P.n = P.n * (1 + card B) := by ring
      _ ≤ G g := w063314 hG (by omega) (by omega)
  have hN' : card B * P.n ≤ G g := by
    have h := hN
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
    omega
  have w132971 : ∀ l, w854558 (G g) E.y (ξ l) := by
    rintro (t | p)
    · exact w968506 (w424165 hG g) (hx (T t))
    · exact w625383 p.1 p.2
  obtain ⟨w829693, w642583, w774704⟩ := hR E (G g) (Fin (P.M + 1)) P.x (Finset.univ.image ξ)
    ⟨show card (Fin P.n) ≤ G g by simp only [Fintype.card_fin]; omega, show card (Fin (P.M + 1)) ≤ G g by simp only [Fintype.card_fin]; omega,
      fun l => w968506 (w424165 hG g) (hx l)⟩
    ⟨Finset.card_image_le.trans (by simpa using hN), fun f hf => by
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hf
      exact w132971 l⟩
    (fun f _ => by
      rw [show gen P.x = ⊤ from P.w501751]
      exact IntermediateField.mem_top)

  have w643367 : ∀ {k : ℕ} {f : P.K}, k ≤ 99 → w854558 (G^[k] g) E.y f → w854558 (G' g) E.y f :=
    fun hk hf => w968506 (w659456 w633919 hk g) hf
  have hInv : ∀ {k : ℕ} {f : P.K}, w854558 k E.y f → w854558 (G k) E.y f⁻¹ :=
    fun hf => (w395131 E _ _ _ hf hf).2.2.2.1
  have w188932 : ∀ s (p : B × Fin P.n), w854558 (G (G (G g))) E.y (P.w107538 s (u p.1 p.2)) := by
    intro s p
    have hc : ∀ m : ℤ, m.natAbs ≤ 1 → w854558 (G (G g)) E.y (m : P.K) := fun m hm =>
      (w395131 E _ _ _ (w625383 p.1 p.2) (w625383 p.1 p.2)).2.2.2.2.2 m (hm.trans (Nat.one_le_two_pow))
    refine w065240 E (G (G g)) (P.w107538 s) (u p.1 p.2) ⟨show card (Fin P.n) ≤ G (G g) by
      simp only [Fintype.card_fin]; omega, show card (Fin P.n) ≤ G (G g) by simp only [Fintype.card_fin]; omega,
      fun l => ?_⟩ (w968506 (w424165 hG _) (w625383 p.1 p.2))
    show w854558 (G (G g)) E.y (P.w107538 s (P.x (T l)))
    rw [w241891 l s]
    split_ifs
    · simpa using hc 1 (by norm_num)
    · simpa using hc 0 (by norm_num)
  have w758730 : ∀ β, w854558 (G^[6] g) E.y (P.w965591 (u β))⁻¹ := by
    intro β
    have w023342 : ∀ i j, w854558 (G (G (G (G g)))) E.y (P.w107538 j (u β i) / u β i) := fun i j => by
      rw [div_eq_mul_inv]
      exact (w395131 E _ _ _ (w188932 j (β, i))
        (w968506 (w424165 hG _) (hInv (w625383 β i)))).2.1
    have w557112 := (w495136 E (G (G (G (G g)))) (Fin P.n)).2 (Matrix.of fun i j => P.w107538 j (u β i) / u β i)
      (by simp only [Fintype.card_fin]; omega) w023342
    exact hInv w557112
  have w403273 : ∀ p : B × Fin P.n, w854558 (G^[5] g) E.y (aeval (ξ ∘ v710062 p) (pderiv none (Q p)))⁻¹ := by
    intro p
    refine hInv ((w495136 E (G (G (G g))) (Option (Fin P.n))).1 (ξ ∘ v710062 p) _ (fun o => ?_)
      ⟨pderiv none (Q p), 1, w586498 (w745953 hG _) (w954167 (hQb p) none),
        w002415 _, by simp, by simp⟩)
    rw [w901032]
    cases o with
    | none => exact w968506 ((w424165 hG _).trans (w424165 hG _)) (w625383 p.1 p.2)
    | some t => exact w968506 (w496146 hG (Nat.zero_le 3) le_rfl) (hx (T t))
  let w209888 := Finset.univ.image fun p : B × Fin P.n => (u p.1 p.2)⁻¹
  let w608183 := Finset.univ.image fun q : Fin P.n × (B × Fin P.n) => P.w107538 q.1 (u q.2.1 q.2.2)
  let w248003 := Finset.univ.image fun β => (P.w965591 (u β))⁻¹
  let E6 := Finset.univ.image fun p : B × Fin P.n => (aeval (ξ ∘ v710062 p) (pderiv none (Q p)))⁻¹
  refine ⟨w829693 ∪ Finset.univ.image ξ ∪ w209888 ∪ w608183 ∪ w248003 ∪ E6, ⟨?_, ?_⟩, ?_⟩
  · have c1 := w642583.1
    have c2 : (Finset.univ.image ξ).card ≤ G g := Finset.card_image_le.trans (by simpa using hN)
    have w915672 : w209888.card ≤ G g := Finset.card_image_le.trans (by simpa using hN')
    have w905775 : w608183.card ≤ G (G g) := Finset.card_image_le.trans (by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
      exact w063314 hG (by omega) (by omega))
    have w383179 : w248003.card ≤ g := Finset.card_image_le.trans (by simpa using hB)
    have w550517 : E6.card ≤ G g := Finset.card_image_le.trans (by simpa using hN')
    have hsum : (w829693 ∪ Finset.univ.image ξ ∪ w209888 ∪ w608183 ∪ w248003 ∪ E6).card ≤
        w829693.card + (Finset.univ.image ξ).card + w209888.card + w608183.card + w248003.card + E6.card := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      exact Finset.card_union_le _ _
    have w911673 : 6 * G (G g) ≤ G (G (G g)) := w063314 hG (by omega) (by omega)
    have hfin : G (G (G g)) ≤ G' g := w659456 w633919 (by norm_num : 3 ≤ 99) g
    omega
  · intro f hf
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, w209888, w608183, w248003, E6] at hf
    rcases hf with ((((hf | ⟨l, rfl⟩) | ⟨p, rfl⟩) | ⟨q, rfl⟩) | ⟨β, rfl⟩) | ⟨p, rfl⟩
    · exact w643367 (k := 2) (by norm_num) (w642583.2 f hf)
    · exact w643367 (k := 1) (by norm_num) (w132971 l)
    · exact w643367 (k := 2) (by norm_num) (hInv (w625383 p.1 p.2))
    · exact w643367 (k := 3) (by norm_num) (w188932 q.1 q.2)
    · exact w643367 (by norm_num) (w758730 β)
    · exact w643367 (by norm_num) (w403273 p)

  intro F _ _ z hz
  have hmem : ∀ f, (f ∈ w829693 ∨ f ∈ Finset.univ.image ξ ∨ f ∈ w209888 ∨ f ∈ w608183 ∨ f ∈ w248003 ∨ f ∈ E6) → f ∈ z.A := by
    intro f hf
    apply hz
    simp only [Finset.mem_union]
    tauto
  have w892859 : ∀ l, ξ l ∈ z.A := fun l =>
    hmem _ (Or.inr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
  have w983910 : ∀ p : B × Fin P.n, (u p.1 p.2)⁻¹ ∈ z.A := fun p =>
    hmem _ (Or.inr (Or.inr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ p)))))
  have w976226 : ∀ s l, P.w107538 s (ξ l) ∈ z.A := by
    rintro s (t | p)
    · show P.w107538 s (P.x (T t)) ∈ z.A
      rw [w241891 t s]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    · exact hmem _ (Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ (s, p)))))))
  have w257781 : ∀ β, (P.w965591 (u β))⁻¹ ∈ z.A := fun β =>
    hmem _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ β)))))))
  have w556976 : ∀ p, (aeval (ξ ∘ v710062 p) (pderiv none (Q p)))⁻¹ ∈ z.A := fun p =>
    hmem _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ p)))))))
  have w715335 : ∀ p, z.val (aeval (ξ ∘ v710062 p) (pderiv none (Q p))) ≠ 0 := fun p =>
    (v122144 z (w921950 z (ξ ∘ v710062 p) (fun o => w892859 _) _).1 (w556976 p) (by rw [w901032]; exact w146387 p)).1
  have htan := w164669 (fun s => P.w107538 s) ξ ρ hρ (fun s t => w241891 t s) z w892859 w976226
    (w158279 ξ Q z w892859 w715335)
  have w700477 : ∀ p, v992012 (G (G (G g))) (ρ p) := fun p =>
    w903527 (w868765 p) (w586498 (w424165 hG _) (hQb p))
  rcases hF (G (G (G g))) (Fin P.n) (B × Fin P.n) ρ (by omega) w700477 F _ _ htan with hex | hineq
  · exact Or.inl (w211533 (w659456 w633919 (by norm_num : 4 ≤ 99) g) hex)
  right
  intro a b
  let I : B → Fin P.n → Fin P.n ⊕ B × Fin P.n := fun β t => Sum.inr (β, t)
  have hfr : ∀ β, (P.w965591 (u β)) ∈ z.A ∧ w015344 (fun l => z.val (ξ l))
      (fun s l => z.val (P.w107538 s (ξ l))) (I β) = z.val (P.w965591 (u β)) := fun β =>
    w353196 (fun s => P.w107538 s) ξ z (I β) (fun t => hu0 β t) (fun t => w892859 _) (fun t => w983910 (β, t))
      (fun s t => w976226 s _)
  have w713276 : ∀ β, w015344 (fun l => z.val (ξ l)) (fun s l => z.val (P.w107538 s (ξ l))) (I β) ≠ 0 := fun β => by
    rw [(hfr β).2]
    exact (v122144 z (hfr β).1 (w257781 β) (w513829 β)).1
  have key := hineq (I ∘ a) (I ∘ b) (fun w => w713276 (a w)) (fun w => w713276 (b w))
  have heq : w449595 (fun β => z.val (P.w965591 (u β))) (fun β i => z.val (u β i)) a b =
      w449595 (w015344 (fun l => z.val (ξ l)) (fun s l => z.val (P.w107538 s (ξ l))))
        (fun J s => z.val (ξ (J s))) (I ∘ a) (I ∘ b) := by
    have : (fun β => z.val (P.w965591 (u β))) =
        fun β => w015344 (fun l => z.val (ξ l)) (fun s l => z.val (P.w107538 s (ξ l))) (I β) :=
      funext fun β => ((hfr β).2).symm
    rw [this]
    rfl
  rw [heq]
  refine key.trans ?_
  have hc : (g + 1) * card (Fin P.n ⊕ B × Fin P.n) * G (G g) * (P.M + 1) ≤ G (G (G g)) + 1 :=
    (w101150 hG (by omega) (by omega) le_rfl (by omega)).trans (Nat.le_succ _)
  have hhx := w616846 (fun l => z.val (ξ l)) (fun i => z.val (P.x i))
    (by simp only [P.x_zero, v511997]) (G (G g)) g (G (G (G g)))
    (fun l => w774704 F z (fun f hf => hmem f (Or.inl hf)) (ξ l) (Finset.mem_image_of_mem _ (Finset.mem_univ l))) hc
  have w125360 := w744168 w510243 w633919 F g
  have w579870 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hdt := mul_le_mul_of_nonneg_left w125360 w579870
  rw [mul_add, mul_one] at hdt
  linarith

end w439130.w906888.w487073.w451509
