module
public import P.M54750
public import P.M52021
public import P.M20375
public import P.M35996

@[expose] public section

noncomputable section
namespace w387988.w430892
namespace w147652
open MvPolynomial w439130.V.w618655

def v992182 (G : ℕ → ℕ) (g : ℕ) : ℕ := G^[20] (g + (g + 1) * (g + 1) + 1) + G (g + g) + g + g

theorem w175726 {G G' : ℕ → ℕ} (h : v383889 1 G G') (g : ℕ) :
    (v992182 G g + 1) ^ g ≤ G' g ∧ G (v992182 G g) ≤ G' g := by
  obtain ⟨hlt, -, -, hmono, w252694, w004267, -⟩ := w174552 G h.1
  have up : ∀ {x i j : ℕ}, x ≤ G^[i] g → i ≤ j → x ≤ G^[j] g := fun hx hij => hx.trans (hmono _ _ _ _ hij le_rfl)
  have h0 : g ≤ G^[0] g := le_rfl
  have h1 : 1 ≤ G^[1] g := by have := hlt g; simp only [Function.iterate_one]; omega
  have a1 : g + 1 ≤ G^[2] g := (w252694 1 g g 1 (up h0 (by omega)) h1).1
  have a2 : (g + 1) * (g + 1) ≤ G^[3] g := (w252694 2 g _ _ a1 a1).2.1
  have a3 : g + (g + 1) * (g + 1) ≤ G^[4] g := (w252694 3 g _ _ (up h0 (by omega)) a2).1
  have w560602 : g + (g + 1) * (g + 1) + 1 ≤ G^[5] g := (w252694 4 g _ _ a3 (up h1 (by omega))).1
  have w531508 : G^[20] (g + (g + 1) * (g + 1) + 1) ≤ G^[25] g := by
    calc _ ≤ G^[20] (G^[5] g) := hmono 20 20 _ _ le_rfl w560602
      _ = G^[25] g := by rw [← Function.iterate_add_apply]
  have w747348 : g + g ≤ G^[1] g := (w252694 0 g g g h0 h0).1
  have w583709 : G (g + g) ≤ G^[2] g := (w252694 1 g (g + g) (g + g) w747348 w747348).2.2.2.2.2
  have c1 : v992182 G g ≤ G^[28] g := by
    have s1 := (w252694 25 g _ _ w531508 (up w583709 (by omega))).1
    have s2 := (w252694 26 g _ _ s1 (up h0 (by omega))).1
    exact (w252694 27 g _ _ s2 (up h0 (by omega))).1
  have c2 : v992182 G g + 1 ≤ G^[29] g := (w252694 28 g _ _ c1 (up h1 (by omega))).1
  have w915672 : (v992182 G g + 1) ^ g ≤ G^[30] g := (w252694 29 g _ _ c2 (up h0 (by omega))).2.2.1
  have w905775 : G (v992182 G g) ≤ G^[29] g := (w252694 28 g _ _ c1 c1).2.2.2.2.2
  have hj : G^[30] g ≤ G' g := by
    have w687945 : 30 ≤ G^[99] g := le_trans (by norm_num) ((w004267 g).trans (hmono 3 99 g g (by norm_num) le_rfl))
    have w605446 := h.2 g
    simp only [Function.iterate_one, w126701] at w605446
    exact (hmono 30 (G^[99] g) g g w687945 le_rfl).trans w605446
  exact ⟨w915672.trans hj, w905775.trans ((hmono 29 30 g g (by omega) le_rfl).trans hj)⟩

theorem w211533 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : w536890 e t) (he : e ≤ e') :
    w536890 e' t := by
  obtain ⟨H, hH, ⟨hd, hs⟩, hz⟩ := h
  exact ⟨H, hH, ⟨hd.trans he, hs.trans (Nat.pow_le_pow_right (by norm_num) he)⟩, hz⟩

theorem w570274 {E T : Type} [Field E] [CharZero E] [Fintype T] {H : MvPolynomial T E} (hH : H ≠ 0)
    {D : ℕ} (hD : H.totalDegree ≤ D) : ∃ c : T → ℕ, (∀ i, c i ≤ D) ∧ eval (fun i => (c i : E)) H ≠ 0 := by
  classical
  by_contra! w264725
  refine hH (eq_zero_of_eval_zero_at_prod_finset H (fun _ => (Finset.range (D + 1)).image (Nat.cast : ℕ → E))
    (fun i => ?_) fun x hx => ?_)
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree H i).trans hD)
  · choose c hc hcx using fun i => Finset.mem_image.1 (hx i)
    have : x = fun i => (c i : E) := funext fun i => (hcx i).symm
    rw [this]
    exact w264725 c fun i => Nat.lt_succ_iff.1 (Finset.mem_range.1 (hc i))

theorem w955726 {R R' σ : Type} [CommSemiring R] [CommSemiring R'] (f : R →+* R')
    (p : MvPolynomial σ R) : (map f p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset f p)

theorem w518747 {E T : Type} [CommRing E] (c : T → ℕ) (a : MvPolynomial T ℤ) :
    eval (fun i => (c i : E)) (map (Int.castRingHom E) a) = ((eval (fun i => (c i : ℤ)) a : ℤ) : E) := by
  induction a using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem w055239 (S : w192698) {K₀ Ω : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀]
    [IsScalarTower S.k S.E K₀] [Field Ω] [Algebra K₀ Ω] [Algebra S.E Ω] [IsScalarTower S.E K₀ Ω]
    {w737203 : Fin (S.r + 1)} {ζ : Fin (S.r + 1) → K₀} (hζ : S.ω.w402805 w737203 ζ) {T : Finset (Fin (S.r + 1))}
    {c : T → ℕ} {w : Fin (S.r + 1) → S.E}
    (h : w309589 S.E (Sum.elim (fun t : T => algebraMap K₀ Ω (ζ t)) fun l => algebraMap K₀ Ω (ζ l))
      (Sum.elim (fun i => (c i : S.E)) w)) :
    ∃ s : S.G.v294081 S.E, s.v753664 w ∧ w w737203 = 1 ∧ ∀ t : T, w t = c t := by
  have h1 : w w737203 = 1 := by
    have := h (X (Sum.inr w737203) - 1) (by simp [hζ.2.1])
    simpa [sub_eq_zero] using this
  have hT : ∀ t : T, w t = c t := fun t => by
    have := h (X (Sum.inr (t : Fin (S.r + 1))) - X (Sum.inl t)) (by simp)
    simpa [sub_eq_zero] using this
  have hρ : ∀ i, aeval w (S.ρ i) = 0 := fun i => by
    have := h (rename Sum.inr (map (algebraMap S.k S.E) (S.ρ i))) (by
      rw [aeval_rename]
      change aeval (algebraMap K₀ Ω ∘ ζ) _ = 0
      rw [aeval_algebraMap_apply, aeval_map_algebraMap, hζ.2.2 i, map_zero])
    rwa [aeval_rename, show (Sum.elim (fun i => (c i : S.E)) w ∘ Sum.inr) = w from rfl,
      aeval_map_algebraMap] at this
  obtain ⟨s, hs⟩ := w473788.v294081.w345183 (ω := S.ω) S.homogeneous hρ ⟨w737203, hζ.1, by rw [h1]; exact one_ne_zero⟩
  exact ⟨s, hs, h1, hT⟩

end w147652

open w147652 MvPolynomial w439130.V.w618655

theorem w754813 : w147652 := by
  intro G G' w513829 hT w282145 S g θ hS K₀ _ _ _ _ Z w737203 ζ T₀ w512847 hloc q hq w024234
  classical
  obtain ⟨w745958, w146146, hind, hsize⟩ := w512847
  have hr : S.r + 1 ≤ g := by obtain ⟨_, ⟨-, -, -, hr, -⟩, -⟩ := hS; exact hr
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : CharZero K₀ := charZero_of_injective_algebraMap (algebraMap S.E K₀).injective
  let Ω := AlgebraicClosure K₀
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K₀ Ω).injective
  obtain ⟨w105903, w682047, hsz'⟩ := w484115 S (Ω := Ω) hind hsize
  have hT₀ : T₀.card ≤ S.r + 1 := by simpa using Finset.card_le_univ T₀
  obtain ⟨a, ha0, w246921, w546986⟩ := w282145 (g + g) Ω S.E Empty T₀ (Fin (S.r + 1)) (fun i => i.elim)
    (fun t : T₀ => algebraMap K₀ Ω (ζ t)) (fun l => algebraMap K₀ Ω (ζ l)) (by simp; omega) w105903 w682047
    (fun l => w211533 (hsz' l) (by omega))
  set D := v992182 G g with w134855
  have w003901 : g + g ≤ D := by simp only [w134855, v992182]; omega
  have w378007 : G (g + g) ≤ D := by simp only [w134855, v992182]; omega
  set w712124 : MvPolynomial T₀ S.E := map (Int.castRingHom S.E) a with w931121
  have w264028 : w712124 ≠ 0 := by
    rw [w931121, Ne, ← map_zero (map (Int.castRingHom S.E) : MvPolynomial T₀ ℤ →+* _)]
    exact fun h => ha0 (map_injective _ (Int.castRingHom S.E).injective_int h)
  have w161891 : w712124.totalDegree ≤ D := ((w955726 _ _).trans w246921).trans w378007
  have w331657 : ∀ c : T₀ → ℕ, eval (fun i => (c i : S.E)) w712124 = ((eval (fun i => (c i : ℤ)) a : ℤ) : S.E) := by
    intro c
    rw [w931121]
    exact w518747 c a
  obtain ⟨c₀, w309859, hc₀⟩ := w570274 w264028 w161891
  have w673175 : eval (fun i => (c₀ i : ℤ)) a ≠ 0 := fun h => hc₀ (by rw [w331657, h, Int.cast_zero])
  let cc : (T₀ → Fin (D + 1)) → T₀ → ℕ := fun c =>
    if eval (fun i => ((c i : ℕ) : ℤ)) a ≠ 0 then fun i => c i else c₀
  have hcc : ∀ c, (∀ i, cc c i ≤ D) ∧ eval (fun i => (cc c i : ℤ)) a ≠ 0 := by
    intro c
    by_cases h : eval (fun i => ((c i : ℕ) : ℤ)) a ≠ 0
    · simp only [cc, if_pos h]; exact ⟨fun i => Nat.lt_succ_iff.1 (c i).2, h⟩
    · simp only [cc, if_neg h]; exact ⟨w309859, w673175⟩
  choose w w711671 w754122 using fun c => w546986 D (cc c) w003901 (hcc c).1 (hcc c).2
  choose s hs hw1 w738511 using fun c => w055239 S (Ω := Ω) w745958 (w754122 c)
  let e := (Fintype.equivFin (T₀ → Fin (D + 1))).symm
  refine ⟨Fintype.card (T₀ → Fin (D + 1)), fun j => s (e j), fun j => w (e j), ?_, fun j => ⟨hs (e j), fun l =>
    w211533 (w872925 (w711671 (e j) l)) (w175726 w513829 g).2⟩, ?_⟩
  · rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    exact (Nat.pow_le_pow_right (by omega) (hT₀.trans hr)).trans (w175726 w513829 g).1
  intro M _ _ _ _ X
  obtain ⟨P, hPdeg, w810448, w569804⟩ := w763709 S hS w745958 w146146 hloc hq w024234 X
  obtain ⟨H, w152520, w403624, w226715⟩ := w417009 w513829.1 hT.1 ζ T₀ (by simpa using hr) hind hsize P hPdeg w810448
  have w375064 : (H * w712124).totalDegree ≤ D := by
    refine (totalDegree_mul _ _).trans ?_
    have hA : w712124.totalDegree ≤ G (g + g) := (w955726 (Int.castRingHom S.E) a).trans w246921
    have w739702 : D = G^[20] (g + (g + 1) * (g + 1) + 1) + G (g + g) + g + g := rfl
    omega
  obtain ⟨c, w643909, hc⟩ := w570274 (mul_ne_zero w152520 w264028) w375064
  rw [eval_mul] at hc
  have hca : eval (fun i => (c i : ℤ)) a ≠ 0 := fun h => (right_ne_zero_of_mul hc) (by rw [w331657, h, Int.cast_zero])
  refine ⟨e.symm fun i => ⟨c i, Nat.lt_succ_of_le (w643909 i)⟩, fun τ => ?_⟩
  simp only [Equiv.apply_symm_apply]
  set c' : T₀ → Fin (D + 1) := fun i => ⟨c i, Nat.lt_succ_of_le (w643909 i)⟩ with hc'
  have w626819 : cc c' = c := by simp only [cc, hc']; rw [if_pos hca]
  have w070144 : (S.v089970 τ (s c')).v753664 fun l => τ (w c' l) := S.G.w508735 S.homogeneous (τ : S.E →ₐ[S.k] S.E) (hs c')
  have hτ1 : τ (w c' w737203) = 1 := by rw [hw1, map_one]
  have w217862 : Z.w440010 S.E (S.v089970 τ (s c')) := by
    have : S.v089970 τ (s c') ∈ S.w213036 Z := hloc ▸ Set.mem_univ _
    exact this
  have hspec : w309589 S.E ζ fun l => τ (w c' l) := (w473788.v294081.w486827 w146146 w070144 w745958.2.1 hτ1).1 w217862
  have w876124 : aeval (fun t : T₀ => τ (w c' t)) H ≠ 0 := by
    have : (fun t : T₀ => τ (w c' t)) = fun i => (c i : S.E) := by
      funext t; rw [w738511, w626819, map_natCast]
    rw [this]
    exact left_ne_zero_of_mul hc
  exact w569804 _ _ w070144 hτ1 (w226715 S.E _ hspec w876124)

end w387988.w430892
