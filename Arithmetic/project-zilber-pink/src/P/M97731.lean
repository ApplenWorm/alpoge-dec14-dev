import P.M58243
import P.M23190
import P.M19351

noncomputable section
namespace w439130.v262029.v819083.w964330
open MvPolynomial NumberField w439130.V w439130.V.w618655 w439130.V.v817492 w439130.V.v817492.w548160
open w439130.V.w214750.v126221 (subst)
open w439130.v274497 (w588642)
open TrivSqZeroExt

private theorem w744119 {F κ : Type} [Field F] (y : κ → TrivSqZeroExt F F) (p : MvPolynomial κ ℤ) :
    (eval₂ (Int.castRingHom _) y p).fst = eval₂ (Int.castRingHom F) (fun k => (y k).fst) p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [eval₂_C, eval₂_C]; simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp => simp [hp]

private theorem w909791 {F κ : Type} [Field F] [Fintype κ] (y : κ → TrivSqZeroExt F F) (p : MvPolynomial κ ℤ) :
    (eval₂ (Int.castRingHom _) y p).snd =
      ∑ k, (y k).snd * eval₂ (Int.castRingHom F) (fun k => (y k).fst) (pderiv k p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => rw [eval₂_C]; simp
  | add p q hp hq => simp [hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p k hp =>
    simp only [eval₂_mul, eval₂_X, snd_mul, smul_eq_mul, op_smul_eq_mul, hp, w744119, pderiv_mul,
      pderiv_X, Pi.single_apply, mul_ite, mul_one, mul_zero]
    simp only [eval₂_add, eval₂_mul, eval₂_X, apply_ite (eval₂ _ _), eval₂_zero, mul_add, mul_ite, mul_zero,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_mul]
    rw [add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => by ring
    · ring

private theorem w550040 {F γ ι : Type} [Field F] (c : γ → TrivSqZeroExt F F) (t : ι → TrivSqZeroExt F F)
    (θ : TrivSqZeroExt F F) (P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    (w930919 c t θ P).fst = w930919 (fun k => (c k).fst) (fun k => (t k).fst) θ.fst P :=
  w720699.w417466 (fstHom F F F).toRingHom c t θ P

private theorem w002592 {κ : Type} (k : κ) (p q : Polynomial (MvPolynomial κ ℤ)) :
    ((p + q).sum fun n b => Polynomial.monomial n (pderiv k b)) =
      (p.sum fun n b => Polynomial.monomial n (pderiv k b)) + q.sum fun n b => Polynomial.monomial n (pderiv k b) :=
  Polynomial.sum_add_index _ _ _ (fun _ => by simp) (fun _ _ _ => by simp)

private theorem w604276 {κ : Type} (k : κ) (n : ℕ) (a : MvPolynomial κ ℤ) :
    ((Polynomial.monomial n a).sum fun n b => Polynomial.monomial n (pderiv k b)) =
      Polynomial.monomial n (pderiv k a) :=
  Polynomial.sum_monomial_index _ _ (by simp)

private theorem w416389 {F γ ι : Type} [Field F] [Fintype γ] [Fintype ι] (c : γ → TrivSqZeroExt F F)
    (t : ι → TrivSqZeroExt F F) (θ : TrivSqZeroExt F F) (P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    (w930919 c t θ P).snd = ∑ k, (Sum.elim c t k).snd * w930919 (fun k => (c k).fst) (fun k => (t k).fst) θ.fst
      (P.sum fun n b => Polynomial.monomial n (pderiv k b)) +
      w930919 (fun k => (c k).fst) (fun k => (t k).fst) θ.fst (Polynomial.derivative P) * θ.snd := by
  have hfst : (fun k => (Sum.elim c t k).fst) = Sum.elim (fun k => (c k).fst) (fun k => (t k).fst) := by
    funext k; cases k <;> rfl
  have hA : ∀ a, (w021680 c t a).fst = w021680 (fun k => (c k).fst) (fun k => (t k).fst) a := fun a => by
    rw [w021680, coe_eval₂Hom, w744119, hfst]; rfl
  have hB : ∀ a, (w021680 c t a).snd =
      ∑ k, (Sum.elim c t k).snd * w021680 (fun k => (c k).fst) (fun k => (t k).fst) (pderiv k a) := fun a => by
    rw [w021680, coe_eval₂Hom, w909791, hfst]; rfl
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [w930919, w002592, Polynomial.eval₂_add, snd_add, Polynomial.derivative_add] at *
    rw [hp, hq]
    simp only [mul_add, add_mul, Finset.sum_add_distrib]
    ring
  | monomial n a =>
    simp only [w930919, w604276, Polynomial.eval₂_monomial, snd_mul, fst_pow, snd_pow, smul_eq_mul,
      op_smul_eq_mul, hA, hB, Polynomial.derivative_monomial, map_mul, map_natCast, nsmul_eq_mul, Finset.sum_mul,
      Nat.pred_eq_sub_one]
    simp only [mul_assoc]
    ring

private theorem w811663 {F γ ι S : Type} [Field F] [CommRing S] [Algebra F S] (c : γ → F) (t : ι → S)
    (f : MvPolynomial (γ ⊕ ι) ℤ) : w021680 (algebraMap F S ∘ c) t f = aeval t (subst c f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [w021680, subst]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    rcases k with k | k <;> simp [w021680, subst] at hp ⊢ <;> rw [hp]

private theorem w417656 {F γ ι : Type} [Field F] [Fintype γ] [Fintype ι] (c : γ → F) (x u : ι → F)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    (w021680 (algebraMap F (TrivSqZeroExt F F) ∘ c) (fun m => inl (x m) + inr (u m)) P).snd =
      ∑ m, u m * aeval x (pderiv m (subst c P)) := by
  have h : (fun k => (Sum.elim (algebraMap F (TrivSqZeroExt F F) ∘ c) (fun m => inl (x m) + inr (u m)) k).fst) =
      Sum.elim c x := by
    funext k; cases k <;> simp [algebraMap_eq_inl]
  rw [w021680, coe_eval₂Hom, w909791, h, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply, algebraMap_eq_inl, snd_inl, zero_mul,
    Finset.sum_const_zero, zero_add, snd_add, snd_inr]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← w720699.w284044, ← w811663]
  simp [w021680]

private theorem w349370 {F γ ι : Type} [Field F] (c : γ → F) (y : ι → F) (P : MvPolynomial (γ ⊕ ι) ℤ)
    (m : ι) : aeval y (pderiv m (subst c P)) = w021680 c y (pderiv (.inr m) P) := by
  rw [← w720699.w284044, ← w811663]
  rfl

theorem w771825 : w218433 := by
  intro w513829 F _ _ σ _ _ r 𝓛 c₀ x V A γ _ 𝒮 c j ϑ hcj w552858 hreg w721131 hyp i l
  classical
  set t : Fin 𝓛.s → F := fun i => x (.inl (𝓛.e i))
  set z : γ ⊕ Fin 𝓛.s → F := Sum.elim 0 (Pi.single i 1)
  obtain ⟨w547309, hW', w713276⟩ := hreg
  set δ := -(∑ k, z k * w930919 c t ϑ (𝒮.W.sum fun n b => Polynomial.monomial n (pderiv k b))) /
    w930919 c t ϑ (Polynomial.derivative 𝒮.W)
  set w757562 : Fin 𝓛.s → TrivSqZeroExt F F := fun k => inl (t k) + inr (Pi.single i 1 k)
  set θ : TrivSqZeroExt F F := inl ϑ + inr δ
  have e1 : (fun k => ((algebraMap F (TrivSqZeroExt F F) ∘ c) k).fst) = c := by
    funext k; simp [algebraMap_eq_inl]
  have e2 : (fun k => (w757562 k).fst) = t := by funext k; simp [w757562]
  have w694113 : θ.fst = ϑ := by simp [θ]
  have hfst : ∀ P, (w930919 (algebraMap F _ ∘ c) w757562 θ P).fst = w930919 c t ϑ P := fun P => by
    rw [w550040, e1, e2, w694113]
  have hsnd : ∀ P, (w930919 (algebraMap F _ ∘ c) w757562 θ P).snd = 𝒮.v739766 c t ϑ z P := fun P => by
    have w033666 : ∀ k, (Sum.elim (algebraMap F (TrivSqZeroExt F F) ∘ c) w757562 k).snd = z k := by
      rintro (k | k)
      · simp [algebraMap_eq_inl, z]
      · simp only [Sum.elim_inr, w757562, z, snd_add, snd_inl, snd_inr, zero_add]
    rw [w416389, e1, e2, w694113]
    simp only [w033666, w156643.v739766, θ, snd_add, snd_inl, snd_inr, zero_add, δ]
    ring
  have hB0 : w930919 c t ϑ 𝒮.B ≠ 0 := fun h => w713276 l (by simp [w156643.v724479, h])
  have w671926 : w930919 c t ϑ (𝒮.A l) ≠ 0 := fun h => w713276 l (by simp [w156643.v724479, h])
  have hW : w930919 (algebraMap F _ ∘ c) w757562 θ 𝒮.W = 0 := by
    refine TrivSqZeroExt.ext ?_ ?_
    · rw [hfst]; exact w547309
    · rw [hsnd]; simp only [w156643.v739766, snd_zero]; field_simp; ring
  have w955620 : IsUnit (w930919 (algebraMap F _ ∘ c) w757562 θ 𝒮.B) :=
    isUnit_iff_isUnit_fst.2 (by rw [hfst]; exact hB0.isUnit)
  obtain ⟨w317217, w559697⟩ := hyp _ w757562 θ hW w955620
  set Y : σ ⊕ Fin r → TrivSqZeroExt F F := fun m => w930919 (algebraMap F _ ∘ c) w757562 θ (𝒮.A m) *
    Ring.inverse (w930919 (algebraMap F _ ∘ c) w757562 θ 𝒮.B)
  have w881476 : ∀ m, Y m * w930919 (algebraMap F _ ∘ c) w757562 θ 𝒮.B = w930919 (algebraMap F _ ∘ c) w757562 θ (𝒮.A m) :=
    fun m => Ring.inverse_mul_cancel_right _ _ w955620
  have w722820 : ∀ m, (Y m).fst = x m := fun m => by
    have h := congrArg TrivSqZeroExt.fst (w881476 m)
    rw [fst_mul, hfst, hfst] at h
    rw [eq_div_of_mul_eq hB0 h, ← w721131]
    rfl
  set u : σ ⊕ Fin r → F := fun m => (Y m).snd
  have w594193 : ∀ m, x m * 𝒮.v739766 c t ϑ z 𝒮.B + u m * w930919 c t ϑ 𝒮.B = 𝒮.v739766 c t ϑ z (𝒮.A m) := fun m => by
    have h := congrArg TrivSqZeroExt.snd (w881476 m)
    rw [snd_mul, smul_eq_mul, op_smul_eq_mul, hfst, hsnd, hsnd, w722820] at h
    exact h
  have w107729 : Y = fun m => inl (x m) + inr (u m) :=
    funext fun m => TrivSqZeroExt.ext (by simp [w722820]) (by simp [u])
  have w000959 : ∀ i' ∉ Finset.univ.map (v456095 𝓛), ∑ m, u m * aeval x (pderiv m (subst c₀ (w215121 𝓛 i'))) = 0 := by
    intro i' hi'
    have h := (w317217 i').resolve_right fun ⟨a, ha⟩ => hi' (ha ▸ Finset.mem_map_of_mem _ (Finset.mem_univ a))
    change w021680 _ Y _ = 0 at h
    rw [w107729] at h
    have h2 : w021680 (algebraMap F (TrivSqZeroExt F F) ∘ c₀) (fun m => inl (x m) + inr (u m)) (w215121 𝓛 i') = 0 := by
      rw [← h]
      simp only [w021680, coe_eval₂Hom, eval₂_rename, Sum.elim_comp_map, ← hcj]
      rfl
    rw [← w417656, h2, snd_zero]
  have w146135 : ∀ i' ∉ Finset.univ.map (v456095 𝓛), ∑ m, A i m * aeval x (pderiv m (subst c₀ (w215121 𝓛 i'))) = 0 := by
    rintro (a | k) hi'
    · have ha : a ∉ Finset.univ.map 𝓛.e := fun h => hi' (by simpa [v456095] using h)
      rw [show w215121 𝓛 (.inl a) = rename (Sum.map id Sum.inl) (𝓛.R a) from rfl,
        w382450.w664252, Fintype.sum_sum_type]
      have h0 : ∀ k, pderiv (Sum.inr k) (rename Sum.inl (subst c₀ (𝓛.R a)) : MvPolynomial (σ ⊕ Fin r) F) = 0 :=
        fun k => pderiv_eq_zero_of_notMem_vars fun hk => by
          obtain ⟨b, -, hb⟩ := Finset.mem_image.1 (vars_rename _ _ hk)
          exact Sum.inl_ne_inr hb
      simp only [h0, map_zero, mul_zero, Finset.sum_const_zero, add_zero, pderiv_rename Sum.inl_injective,
        aeval_rename, w349370]
      rw [← (w552858.w717806 i).2 a ha]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    · simp only [show w215121 𝓛 (.inr k) = 𝓛.ρ k from rfl, w349370]
      rw [← (w552858.w717806 i).1 k]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hE := (w513829 F σ r 𝓛 c₀ x V A w552858).2 (u - A i) (fun m hm => by
      obtain ⟨i', -, rfl⟩ := Finset.mem_map.1 hm
      have h := w559697 i'
      change Y _ = w757562 i' at h
      simp only [Pi.sub_apply, u, h, w757562, snd_add, snd_inl, snd_inr, zero_add]
      simp [v456095, w552858.w108307, Pi.single_apply, eq_comm])
    (fun i' hi' => by simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, w000959 i' hi', w146135 i' hi', sub_zero])
  have hul : u l = A i l := sub_eq_zero.1 (congrFun hE l)
  have hxl : x l = w930919 c t ϑ (𝒮.A l) / w930919 c t ϑ 𝒮.B := by rw [← w721131]; rfl
  have h2 := w594193 l
  rw [← hul, hxl] at *
  simp only [w156643.w481404]
  field_simp at h2 ⊢
  linear_combination -h2

end w439130.v262029.v819083.w964330
