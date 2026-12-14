module
public import P.M82874
public import P.M88703
public import P.M31082

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w450190

open w883580 w357961 w357961.w080701 w903466 w920300.w502244 w920300.v307400 w920300.v307400.w567058

section w710782

variable {Pl w776805 σ : Type} (e : w561867 Pl w776805 σ)

def v932501 (q : σ → ℕ) : Pl ⊕ w776805 → Type
  | Sum.inl π => Box fun i : Fin 2 => q (w109165 e π i)
  | Sum.inr i => ZMod (q (e (Sum.inr i)))

instance v932501.v363254 (q : σ → ℕ) [∀ α, NeZero (q α)] : ∀ x, Fintype (v932501 e q x)
  | Sum.inl _ => inferInstanceAs (Fintype (Box _))
  | Sum.inr _ => inferInstanceAs (Fintype (ZMod _))

def split (q : σ → ℕ) (X : Box q) : ∀ x, v932501 e q x
  | Sum.inl π => fun i => X (w109165 e π i)
  | Sum.inr i => X (e (Sum.inr i))

private theorem w803393 (q : σ → ℕ) : Function.Injective (split e q) := by
  intro X X' h
  funext α
  obtain ⟨y, rfl⟩ := e.surjective α
  rcases y with ⟨π, i⟩ | i
  · have h1 : (fun i => X (w109165 e π i)) = fun i => X' (w109165 e π i) := congrFun h (Sum.inl π)
    exact congrFun h1 i
  · exact congrFun h (Sum.inr i)

private theorem w911295 (q : σ → ℕ) [∀ α, NeZero (q α)] (x : Pl ⊕ w776805) :
    Fintype.card (v932501 e q x) =
      Sum.elim (fun π => ∏ i : Fin 2, q (w109165 e π i)) (fun i => q (e (Sum.inr i))) x := by
  rcases x with π | i
  · show Fintype.card (Box fun i : Fin 2 => q (w109165 e π i)) = _
    simp [Fintype.card_pi, ZMod.card]
  · show Fintype.card (ZMod (q (e (Sum.inr i)))) = _
    simp [ZMod.card]

theorem w064388 [Fintype σ] [Fintype Pl] [Fintype w776805] [DecidableEq (Pl ⊕ w776805)] (q : σ → ℕ)
    [∀ α, NeZero (q α)] : Function.Bijective (split e q) := by
  classical
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨w803393 e q, ?_⟩
  rw [Fintype.card_pi, Fintype.card_pi]
  simp only [w911295, ZMod.card]
  rw [← Equiv.prod_comp e, Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_prod_type]
  rfl

theorem w263571 [Fintype σ] [DecidableEq σ] [Fintype Pl] [Fintype w776805] [DecidableEq (Pl ⊕ w776805)] (q : σ → ℕ)
    [∀ α, NeZero (q α)] {X : w131897 → Box q} (hX : w369767 X) : w369767 fun o => split e q (X o) :=
  w357961.w080701.w063112.w523873 hX (Equiv.ofBijective _ (w064388 e q))

end w710782

section w326355

variable {Pl w776805 σ : Type} (e : w561867 Pl w776805 σ)

private theorem w863259 {w : w883580.w178017} {A B : w.A.M.F} (hA : w530770 A A = w530770 A B) (hB : w530770 B A = w530770 B B) :
    A = B := by
  have h1 : w530770 A B = w530770 B A := by unfold w530770; rw [dist_comm]; ring
  have w732227 : w530770 A A = w225675 A ^ 2 := by unfold w530770; simp
  have w808111 : w530770 B B = w225675 B ^ 2 := by unfold w530770; simp
  have hAB : w530770 A B = (w225675 A ^ 2 + w225675 B ^ 2 - dist A B ^ 2) / 2 := rfl
  have hd : dist A B ^ 2 = 0 := by nlinarith
  exact dist_eq_zero.mp (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hd)

private theorem w298875 {w : w883580.w178017} {K : Set w.A.M.F} (hK : w062227 K) {ι : Type} (s : Finset ι)
    (u : ι → w.A.M.F) (hu : ∀ i ∈ s, u i ∈ K) : w381257 s u ∈ K := by
  unfold w381257
  have key : ∀ l : List ι, (∀ i ∈ l, u i ∈ K) → (l.map u).foldr (· ⊞₂ ·) 0 ∈ K := by
    intro l
    induction l with
    | nil => intro _; exact hK.zero
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact hK.box _ (h a (by simp)) _ (ih fun i hi => h i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.mp hi)

private theorem w121479 {Q : σ → ℕ} (u : ℤ) (Y : Box Q) (π : Pl) (i : Fin 2) :
    (w581582.w381272 u (fun i => Y (w109165 e π i)) i : ZMod (Q (w109165 e π i))) =
      e.w381272 u Y (w109165 e π i) := by
  show w581582.w013313 u (fun i => Y (w109165 e π i)) i = e.w013313 u Y (e (Sum.inl (π, i)))
  unfold w561867.w013313
  rw [e.symm_apply_apply]
  fin_cases i
  · rfl
  · rfl

private theorem w316580 (i : w776805) : ¬ e.w907039 (e (Sum.inr i)) := by
  rintro ⟨π, h⟩
  have := e.injective h
  simp at this

end w326355

section w913334


variable {w : w883580.w178017} {Pl w776805 σ : Type} [Fintype Pl] [Fintype w776805] [Fintype σ] [DecidableEq σ]
  [DecidableEq (Pl ⊕ w776805)] (e : w561867 Pl w776805 σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)]

def v975481 (J : ∀ α, w889322 w (ZMod (Q α))) (u : ℤ) : ∀ x, w889322 w (v932501 e Q x)
  | Sum.inl π => w479061 w581582 (fun i => J (w109165 e π i)) u
  | Sum.inr i => J (e (Sum.inr i))

theorem w849491 (J : ∀ α, w889322 w (ZMod (Q α))) (u : ℤ) (X : w131897 → Box Q) (hX : w369767 X) :
    (w479061 e J u).Y X = (w889322.v361912 (v975481 e J u)).Y fun o => split e Q (X o) := by
  set S : w131897 → Box Q := fun o => e.w381272 u (X o) with w677583
  have hS : w369767 S := v477383.w723595 (e.w259327 u) X hX
  have hSc := (w357961.w080701.w834876 (E := fun α o => S o α)).mp hS
  set x : σ → w.A.M.F := fun α => (J α).Y fun o => S o α with w099048
  have hN : ∀ α, w521195 (x α) ∧ v050344 (fun o => S o α) (x α) := fun α =>
    ⟨w518011 ((J α).mean _ (hSc.1 α)), (J α).fix _ (hSc.1 α)⟩
  obtain ⟨K, hK, hxK, -⟩ := w357961.w080701.w525773 hSc.2 hN
  set g : Pl ⊕ w776805 → w.A.M.F :=
    Sum.elim (fun π => w381257 Finset.univ fun i : Fin 2 => x (w109165 e π i)) (fun i => x (e (Sum.inr i)))
    with w799495
  have hL : (w479061 e J u).Y X = w381257 Finset.univ x := rfl
  have hR : (w889322.v361912 (v975481 e J u)).Y (fun o => split e Q (X o)) = w381257 Finset.univ g := by
    show w381257 _ _ = w381257 _ _
    apply w357961.w080701.w660159
    intro y _
    rcases y with π | i
    · show w381257 Finset.univ (fun i : Fin 2 =>
          (J (w109165 e π i)).Y fun o => w581582.w381272 u (fun i => X o (w109165 e π i)) i) = _
      apply w357961.w080701.w660159
      intro i _
      show (J (w109165 e π i)).Y _ = (J (w109165 e π i)).Y _
      congr 1
      funext o
      exact w121479 e u (X o) π i
    · show (J (e (Sum.inr i))).Y _ = (J (e (Sum.inr i))).Y _
      congr 1
      funext o
      exact (e.w034583 u (X o) _ (w316580 e i)).symm
  rw [hL, hR]
  have w333139 : ∀ y, g y ∈ K := by
    intro y
    rcases y with π | i
    · exact w298875 hK _ _ fun i _ => hxK _
    · exact hxK _
  have hAK : w381257 Finset.univ x ∈ K := w298875 hK _ _ fun i _ => hxK i
  have hBK : w381257 Finset.univ g ∈ K := w298875 hK _ _ fun y _ => w333139 y
  have key : ∀ z ∈ K, w530770 z (w381257 Finset.univ x) = w530770 z (w381257 Finset.univ g) := by
    intro z hz
    rw [w357961.w080701.w368836.w862793 hK hz (fun i _ => hxK i),
      w357961.w080701.w368836.w862793 hK hz (fun y _ => w333139 y)]
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun π _ => ?_
    show _ = w530770 z (w381257 Finset.univ fun i : Fin 2 => x (w109165 e π i))
    rw [w357961.w080701.w368836.w862793 hK hz (fun i _ => hxK _)]
    rfl
  exact w863259 (key _ hAK) (key _ hBK)

theorem w279548 {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ)
    (J : ∀ α, w889322 w (ZMod (Q α))) (X : w131897 → Box Q) (hX : w369767 X) :
    (v477383.w482450 hν pt t R fun v => w479061 e J (ν v)).Y X =
      (v477383.w482450 hν pt t R fun v => w889322.v361912 (v975481 e J (ν v))).Y fun o => split e Q (X o) := by
  show v477383.w358466 hν pt t R _ X = v477383.w358466 hν pt t R _ _
  unfold v477383.w358466 v477383.w143472
  simp only [w849491 e J _ X hX]

theorem w021856 {sc : w816080} {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.w514595 sc (Q α) (st α)) (u : ℤ)
    (x : Pl ⊕ w776805) {t : ℝ≥0} (ht : 0 < t) {R : ℕ} (hR : 2 * ((t : ℝ) * sc.G + 2) ≤ R) :
    v477383.w790130 (v975481 e (fun α => (J α).tow223076.tow889322) u x) (R / t) (2 * sc.e) := by
  have he : 0 ≤ sc.e := sc.w126749.le
  rcases x with π | i
  · have h := w920300.w502244.w084382.w929443 (fun i : Fin 2 => J (w109165 e π i))
      (w581582.w381272 u) (w581582.w259327 u) ht (R := R) (by simpa using hR)
    simp only [Fintype.card_fin, Nat.cast_ofNat] at h
    exact h
  · have hG : 0 ≤ (t : ℝ) * sc.G := mul_nonneg t.2 (by linarith [sc.w487912, sc.w935568])
    let g : ZMod (Q (e (Sum.inr i))) → Box fun _ : Unit => Q (e (Sum.inr i)) := fun z _ => z
    have hg : v527728 g := v477383.w546029 (Equiv.funUnique Unit _).symm
    have h := w920300.w502244.w084382.w929443 (fun _ : Unit => J (e (Sum.inr i))) g hg ht (R := R)
      (by simp; linarith)
    intro X hX
    obtain ⟨v, w573381, hd⟩ := h X hX
    refine ⟨v, w573381, ?_⟩
    have hY : (v477383.v663963 g hg (w889322.v361912 fun _ : Unit => (J (e (Sum.inr i))).tow223076.tow889322)).Y X =
        (J (e (Sum.inr i))).tow223076.tow889322.Y X := by
      show w381257 Finset.univ _ = _
      rw [Finset.univ_unique, w357961.w080701.w068635]
    rw [hY] at hd
    show dist v ((J (e (Sum.inr i))).tow223076.tow889322.Y X) ≤ 2 * sc.e
    simp at hd
    linarith

end w913334

end w920300.w450190
