import P.M21329
import P.M80986
import P.M83787

namespace w439130.V.w121505
open MvPolynomial NumberField Module Height w439130.V.w618655 w295280
open Fintype (card)
open w439130.w966260.w930355 (v721114)

namespace w295280

theorem w903527 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {b : ℕ}
    {P : MvPolynomial σ ℤ} (h : v992012 b P) : v992012 b (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun _ _ _ _ h => Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using h.2

theorem w586498 {σ : Type} {b b' : ℕ} {P : MvPolynomial σ ℤ} (h : b ≤ b') (hP : v992012 b P) :
    v992012 b' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem w211533 {σ F : Type} [CommRing F] {b b' : ℕ} {t : σ → F} (h : b ≤ b')
    (ht : w536890 b t) : w536890 b' t :=
  let ⟨H, h0, hb, hz⟩ := ht
  ⟨H, h0, w586498 h hb, hz⟩

end w295280

theorem w259263 : w295280 := by
  intro hreg w855606 w448920 w578199 hdiag g σ ν _ _ _ _ ρ hcard hρ F _ _ w795580 x v htan
  by_cases hex : w536890 (w642877 g) (x ∘ .inl)
  · exact .inl hex
  right
  have hσ : card σ ≤ g := (Nat.le_add_right _ _).trans (Fintype.card_sum (α := σ) (β := ν) ▸ hcard)
  have hν : card ν ≤ g := (Nat.le_add_left _ _).trans (Fintype.card_sum (α := σ) (β := ν) ▸ hcard)
  obtain ⟨w862875, hs₀, -⟩ := w855606.2
  have : IsEmpty (Fin w862875.s) := by rw [hs₀]; infer_instance
  have w740289 : ∀ i, v721114 2 (size (g + 1)) (equations (π := Empty) ρ i) := by
    rintro (t | l)
    · exact ⟨by simp [equations], by simp [equations, w439130.w966260.w930355.w526300]⟩
    · exact w920146 (by norm_num) le_rfl ((Nat.le_succ g).trans (v986156 _))
        (w903527 Sum.inr_injective (hρ l))
  obtain ⟨𝒢, ε, c, e, hc, -, hT, w549761⟩ := w448920 ℚ F w862875 (g + 1) 2 (g + 1) Empty (σ ⊕ ν) Empty.elim
    (Finset.univ.image Sum.inl) (equations ρ) x (by omega) le_rfl le_rfl
    (by rw [Fintype.card_empty, zero_add]; exact hcard.trans (Nat.le_succ g |>.trans Nat.lt_two_pow_self.le))
    (fun k => k.elim) w740289 (w537726 htan _)
  let ψ : σ → Fin 𝒢.s := fun s => e (.inr ⟨.inl s, Finset.mem_image_of_mem _ (Finset.mem_univ s)⟩)
  have hψ : Function.Bijective ψ := by
    refine ⟨fun s t h => ?_, fun b => ?_⟩
    · simpa using e.injective h
    · rcases hb : e.symm b with k | ⟨i, hi⟩
      · exact isEmptyElim k
      · obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hi
        exact ⟨s, by rw [← e.apply_symm_apply b, hb]⟩
  let φ : Fin 𝒢.s → σ := (Equiv.ofBijective ψ hψ).symm
  have hψφ : ∀ b, ψ (φ b) = b := (Equiv.ofBijective ψ hψ).apply_symm_apply
  have w736347 : ∀ b, 𝒢.T b = c (.inl (φ b)) := fun b =>
    (congrArg 𝒢.T (hψφ b).symm).trans (hT _)
  have hφ : Function.Injective φ := (Equiv.ofBijective ψ hψ).symm.injective
  have hs : 𝒢.s ≤ g + 1 := by
    have := Fintype.card_congr (Equiv.ofBijective ψ hψ)
    rw [Fintype.card_fin] at this
    omega
  have w970366 : ∀ l, c l ∈ 𝒢.z.A := fun l => (hc l).1.1
  have hx : x = 𝒢.z.val ∘ c := funext fun l => (hc l).2.symm
  have hxq : ∀ q, aeval x q = 𝒢.z.val (aeval c q) := fun q => by
    rw [hx, (w921950 𝒢.z c w970366 q).2]
  have w262821 : 𝒢.w131981 (g + 1) 2 (g + 1 + w353121 (g + 1) 1) 2 := by
    refine ⟨hs, by omega, le_rfl, fun H hH w837062 w579418 => hex ⟨rename φ H, fun h0 => hH ?_, ?_, ?_⟩⟩
    · exact rename_injective φ hφ (h0.trans (map_zero _).symm)
    · exact w586498 (w463064 g) (w903527 hφ (b := size (w001898 g)) w837062)
    · have w990265 : (x ∘ Sum.inl) ∘ φ = 𝒢.z.val ∘ 𝒢.T := funext fun b => by simp [w736347, hx]
      rw [aeval_rename, w990265]
      exact w579418
  have hR := hreg F 𝒢 (g + 1) 2 (g + 1 + w353121 (g + 1) 1)
  have w559697 := hR.2.1 le_rfl
  have w058356 : ∀ b l, 𝒢.D b (c l) ∈ 𝒢.z.A := fun b l =>
    (hR.2.2.2.2.2.1 (c l) (𝒢.D b) w262821 (hc l).1 fun i => w559697.1.2 b i).1
  have hrel : ∀ l : ν, ∃ P : MvPolynomial (Option (Fin 𝒢.s)) ℤ, v721114 2 (size (w001898 g)) P ∧
      aeval (fun o => o.elim (c (.inr l)) 𝒢.T) P = 0 ∧
      aeval (fun o => 𝒢.z.val (o.elim (c (.inr l)) 𝒢.T)) (pderiv none P) ≠ 0 := fun l =>
    (w578199 F 𝒢 (Fin 𝒢.s) 𝒢.T).2 (g + 1) 2 (g + 1 + w353121 (g + 1) 1) (c (.inr l)) w262821 𝒢.basis.1
      w559697.2 (hc _).1 fun d hd => by rw [hR.2.2.1 d]; simp [hd]
  choose P w687772 w463814 w249372 using hrel
  let R : ν → MvPolynomial (Option σ) ℤ := fun l => rename (Option.map φ) (P l)
  have w428092 : Function.Injective (Option.map φ) := Option.map_injective hφ
  have hcR : ∀ l, aeval c (v211985 R l) = 0 := fun l => by
    have hf : c ∘ ((fun o : Option σ => o.elim (Sum.inr l : σ ⊕ ν) Sum.inl) ∘ Option.map φ) =
        fun o => o.elim (c (.inr l)) 𝒢.T := by
      funext o
      cases o with
      | none => rfl
      | some b => simp [w736347]
    simp only [v211985, R, rename_rename, aeval_rename, hf]
    exact w463814 l
  have hz : ∀ l, aeval x (v211985 R l) = 0 := fun l => by rw [hxq, hcR, v767216]
  have w585416 : ∀ l, aeval (x ∘ fun o : Option σ => o.elim (.inr l) .inl) (pderiv none (R l)) ≠ 0 := by
    intro l
    have e1 : pderiv none (R l) = rename (Option.map φ) (pderiv none (P l)) := pderiv_rename w428092 none (P l)
    have hf : (x ∘ fun o : Option σ => o.elim (Sum.inr l : σ ⊕ ν) Sum.inl) ∘ Option.map φ =
        fun o => 𝒢.z.val (o.elim (c (.inr l)) 𝒢.T) := by
      funext o
      cases o with
      | none => simp [hx]
      | some b => simp [w736347, hx]
    rw [e1, aeval_rename, hf]
    exact w249372 l
  have w910205 : ∀ s l, ∑ k, v s k * aeval x (pderiv k (v211985 R l)) = 0 := by
    intro s l
    have w483853 : ∀ q : MvPolynomial (σ ⊕ ν) ℤ, aeval c q = 0 →
        ∑ k, 𝒢.z.val (𝒢.D (ψ s) (c k)) * aeval x (pderiv k q) = 0 := fun q hq => by
      have h := w802438 𝒢.z (𝒢.D (ψ s)) c w970366 (fun k => w058356 _ k) q
      rw [hq, map_zero, v767216, ← hx] at h
      exact h.symm
    have hw : (fun k => 𝒢.z.val (𝒢.D (ψ s) (c k))) = v s := by
      refine w129881 htan s _ (fun t => ?_) (fun j => w483853 _ ?_)
      · have h1 : c (.inl t) = 𝒢.T (ψ t) :=
          (hT ⟨.inl t, Finset.mem_image_of_mem _ (Finset.mem_univ t)⟩).symm
        simp only [h1, 𝒢.dual, hψ.1.eq_iff]
        split_ifs <;> simp [v511997, v767216]
      · have h := w549761 (.inr j) (by simp)
        simpa [equations, aeval_rename] using h
    have h := w483853 _ (hcR l)
    simpa only [congrFun hw] using h
  have w889800 : v732650 (v211985 R) x v := w291608 R x v hz w585416 htan.2.2.1 w910205
  have hRb : ∀ l, v992012 (2 ^ 2 ^ w001898 g) (R l) := fun l => w903527 w428092 (w687772 l)
  have hν' : card ν ≤ 2 ^ 2 ^ w001898 g := hν.trans (w719243 g).le
  rcases hdiag g (2 ^ w001898 g) σ ν R hσ hν' hRb F x v w889800 with w647923 | hbound
  · exact absurd (w211533 (w329221 w795580) w647923) hex
  intro a b ha hb
  have h := hbound a b ha hb
  dsimp only at h
  have hβ : (g : ℝ) + 1 ≤ 2 ^ 2 ^ w001898 g := by
    have h' : g + 1 ≤ 2 ^ 2 ^ w001898 g := w719243 g
    exact_mod_cast h'
  have hinv : (1 / 2 ^ 2 ^ w001898 g : ℝ) ≤ 1 / ((g : ℝ) + 1) :=
    one_div_le_one_div_of_le (Nat.cast_add_one_pos g) hβ
  have w693242 : 0 ≤ ∑ i, logHeight₁ (x (.inl i)) := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
  have w789863 : 0 ≤ ∑ j, logHeight₁ (x (.inr j)) := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
  have h1 : (1 / 2 ^ 2 ^ w001898 g : ℝ) * ∑ i, logHeight₁ (x (.inl i)) ≤
      1 / ((g : ℝ) + 1) * ∑ l, logHeight₁ (x l) := by
    rw [Fintype.sum_sum_type]
    calc (1 / 2 ^ 2 ^ w001898 g : ℝ) * ∑ i, logHeight₁ (x (.inl i))
        ≤ 1 / ((g : ℝ) + 1) * ∑ i, logHeight₁ (x (.inl i)) := mul_le_mul_of_nonneg_right hinv w693242
      _ ≤ 1 / ((g : ℝ) + 1) * (∑ i, logHeight₁ (x (.inl i)) + ∑ j, logHeight₁ (x (.inr j))) :=
        mul_le_mul_of_nonneg_left (by linarith) (one_div_pos.mpr (Nat.cast_add_one_pos g)).le
  have h2 : (w160121 (g + finrank ℚ F) (2 ^ w001898 g) : ℝ) ≤ w642877 g := by
    exact_mod_cast w329221 w795580
  linarith

end w439130.V.w121505
