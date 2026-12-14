import Mathlib
import P.M78230
import P.M13901
import P.M87824

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w211692.S

namespace w786939

section Lie

variable {C : Type} [Field C] [CharZero C]

theorem w424652 (P : (Fin 3 → C) → Prop) (w081924 : ∀ p q, P p → P q → P (p + q))
    (w239453 : ∀ (t : C) p, P p → P (t • p)) (h0 : P ![1, 0, 0]) (h1 : P ![0, 1, 0])
    (h2 : P ![0, 0, 1]) : ∀ p, P p := by
  intro p
  have e : p = p 0 • ![1, 0, 0] + p 1 • ![0, 1, 0] + p 2 • ![0, 0, 1] := by
    ext j; fin_cases j <;> simp
  rw [e]
  exact w081924 _ _ (w081924 _ _ (w239453 _ _ h0) (w239453 _ _ h1)) (w239453 _ _ h2)

theorem w646787 (p : Fin 3 → C) : w059037 p 0 = 0 := by
  ext j; fin_cases j <;> simp [w059037]

theorem w753268 (p : Fin 3 → C) : w059037 0 p = 0 := by
  ext j; fin_cases j <;> simp [w059037]

theorem w776709 : w059037 (![1, 0, 0] : Fin 3 → C) ![0, 1, 0] = ![1, 0, 0] := by
  ext j; fin_cases j <;> simp [w059037]

theorem w918559 : (1 / 2 : C) • w059037 (![1, 0, 0] : Fin 3 → C) ![0, 0, 1] = ![0, 1, 0] := by
  ext j; fin_cases j <;> simp [w059037]

theorem w668534 : (-1 : C) • w059037 (![0, 0, 1] : Fin 3 → C) ![0, 1, 0] = ![0, 0, 1] := by
  ext j; fin_cases j <;> simp [w059037]

theorem w389910 : (-1 / 2 : C) • w059037 (![0, 0, 1] : Fin 3 → C) ![1, 0, 0] = ![0, 1, 0] := by
  ext j; fin_cases j <;> simp [w059037]

theorem w870125 (P : (Fin 3 → C) → Prop) (w081924 : ∀ p q, P p → P q → P (p + q))
    (w239453 : ∀ (t : C) p, P p → P (t • p)) (w751357 : ∀ r p, P p → P (w059037 r p)) (p : Fin 3 → C)
    (hp : P p) (w713276 : p ≠ 0) : ∀ q, P q := by
  have he0 : P ![1, 0, 0] := by
    by_cases h2 : p 2 = 0
    · by_cases h1 : p 1 = 0
      · have h0 : p 0 ≠ 0 := by
          intro h0; apply w713276; ext j; fin_cases j <;> simp [h0, h1, h2]
        have e : ((p 0)⁻¹ : C) • p = ![1, 0, 0] := by
          ext j; fin_cases j <;> simp [h0, h1, h2]
        rw [← e]; exact w239453 _ _ hp
      · have e : ((p 1)⁻¹ : C) • w059037 ![1, 0, 0] p = ![1, 0, 0] := by
          ext j; fin_cases j <;> simp [w059037, h1, h2]
        rw [← e]; exact w239453 _ _ (w751357 _ _ hp)
    · have e : ((2 * p 2)⁻¹ : C) • w059037 ![1, 0, 0] (w059037 ![1, 0, 0] p) = ![1, 0, 0] := by
        ext j; fin_cases j <;> simp [w059037] <;> field_simp
      rw [← e]; exact w239453 _ _ (w751357 _ _ (w751357 _ _ hp))
  have he1 : P ![0, 1, 0] := by
    rw [← w389910]; exact w239453 _ _ (w751357 _ _ he0)
  have w441559 : P ![0, 0, 1] := by
    rw [← w668534]; exact w239453 _ _ (w751357 _ _ he1)
  exact w424652 P w081924 w239453 he0 he1 w441559

variable {ι : Type}

theorem w629950 (h : Submodule C (ι → Fin 3 → C)) (w751357 : ∀ u ∈ h, ∀ v ∈ h, w415667 u v ∈ h)
    (hsurj : ∀ (i : ι) (q : Fin 3 → C), ∃ u ∈ h, u i = q) (i k : ι)
    (w441061 : ∀ u ∈ h, u i = 0 → u k = 0) :
    ∃ θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C),
      (∀ p q, θ (w059037 p q) = w059037 (θ p) (θ q)) ∧ ∀ u ∈ h, u k = θ (u i) := by
  choose F hFg hFi using fun p => hsurj i p
  have key : ∀ u ∈ h, F (u i) k = u k := by
    intro u hu
    have hd := h.sub_mem (hFg (u i)) hu
    have := w441061 _ hd (by rw [Pi.sub_apply, hFi, sub_self])
    rwa [Pi.sub_apply, sub_eq_zero] at this
  let L : (Fin 3 → C) →ₗ[C] (Fin 3 → C) :=
    { toFun := fun p => F p k
      map_add' := fun p q => by
        have := key _ (h.add_mem (hFg p) (hFg q))
        simp only [Pi.add_apply, hFi] at this
        exact this
      map_smul' := fun t p => by
        have := key _ (h.smul_mem t (hFg p))
        simp only [Pi.smul_apply, hFi] at this
        exact this }
  have hL : ∀ p, L p = F p k := fun _ => rfl
  have w917028 : Function.Surjective L := by
    intro q
    obtain ⟨u, hu, w483340⟩ := hsurj k q
    exact ⟨u i, by rw [hL, key u hu, w483340]⟩
  have w276723 : Function.Injective L := LinearMap.injective_iff_surjective.mpr w917028
  have hbij : Function.Bijective L := ⟨w276723, w917028⟩
  refine ⟨LinearEquiv.ofBijective L hbij, fun p q => ?_, fun u hu => ?_⟩
  · simp only [LinearEquiv.ofBijective_apply, hL]
    have := key _ (w751357 _ (hFg p) _ (hFg q))
    simp only [w415667, hFi] at this
    exact this
  · simp only [LinearEquiv.ofBijective_apply, hL]
    exact (key u hu).symm

theorem w698124 [Fintype ι] (h : Submodule C (ι → Fin 3 → C))
    (w751357 : ∀ u ∈ h, ∀ v ∈ h, w415667 u v ∈ h)
    (hsurj : ∀ (i : ι) (q : Fin 3 → C), ∃ u ∈ h, u i = q)
    (hN : ∀ i k : ι, i ≠ k → ∃ u ∈ h, u i = 0 ∧ u k ≠ 0) : h = ⊤ := by
  classical
  have w204339 : ∀ a b : ι, a ≠ b → ∀ p, ∃ u ∈ h, u a = 0 ∧ u b = p := by
    intro a b hab
    obtain ⟨u0, hu0, w090600, w720566⟩ := hN a b hab
    refine w870125 (fun q => ∃ u ∈ h, u a = 0 ∧ u b = q) ?_ ?_ ?_ (u0 b)
      ⟨u0, hu0, w090600, rfl⟩ w720566
    · rintro p q ⟨u, hu, ha, hb⟩ ⟨u', hu', ha', hb'⟩
      exact ⟨u + u', h.add_mem hu hu', by simp [ha, ha'], by simp [hb, hb']⟩
    · rintro t p ⟨u, hu, ha, hb⟩
      exact ⟨t • u, h.smul_mem t hu, by simp [ha], by simp [hb]⟩
    · rintro r p ⟨u, hu, ha, hb⟩
      obtain ⟨w, hw, hwb⟩ := hsurj b r
      refine ⟨w415667 w u, w751357 _ hw _ hu, ?_, ?_⟩
      · simp only [w415667, ha, w646787]
      · simp only [w415667, hb, hwb]
  have w789401 : ∀ (A : Finset ι) (b : ι), b ∉ A → ∀ p, ∃ u ∈ h, u b = p ∧ ∀ a ∈ A, u a = 0 := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro b _ p
      obtain ⟨u, hu, hb⟩ := hsurj b p
      exact ⟨u, hu, hb, by simp⟩
    | @insert a A w772803 ih =>
      intro b hb
      have hba : b ≠ a := fun e => hb (e ▸ Finset.mem_insert_self _ _)
      have w203463 : b ∉ A := fun e => hb (Finset.mem_insert_of_mem e)
      have key : ∀ r q, ∃ u ∈ h, u b = w059037 r q ∧ ∀ x ∈ insert a A, u x = 0 := by
        intro r q
        obtain ⟨w, hw, hwb, w056385⟩ := ih b w203463 r
        obtain ⟨z, hz, hza, hzb⟩ := w204339 a b (Ne.symm hba) q
        refine ⟨w415667 w z, w751357 _ hw _ hz, by simp only [w415667, hwb, hzb], ?_⟩
        intro x hx
        rcases Finset.mem_insert.mp hx with hx | hx
        · subst hx; simp only [w415667, hza, w646787]
        · simp only [w415667, w056385 x hx, w753268]
      refine w424652 (fun q => ∃ u ∈ h, u b = q ∧ ∀ x ∈ insert a A, u x = 0)
        ?_ ?_ ?_ ?_ ?_
      · rintro p q ⟨u, hu, hb1, hb2⟩ ⟨u', hu', w489760, hb2'⟩
        exact ⟨u + u', h.add_mem hu hu', by simp [hb1, w489760],
          fun x hx => by simp [hb2 x hx, hb2' x hx]⟩
      · rintro t p ⟨u, hu, hb1, hb2⟩
        exact ⟨t • u, h.smul_mem t hu, by simp [hb1], fun x hx => by simp [hb2 x hx]⟩
      · obtain ⟨u, hu, hb1, hb2⟩ := key ![1, 0, 0] ![0, 1, 0]
        exact ⟨u, hu, hb1.trans w776709, hb2⟩
      · obtain ⟨u, hu, hb1, hb2⟩ := key ![1, 0, 0] ![0, 0, 1]
        exact ⟨(1 / 2 : C) • u, h.smul_mem _ hu, by rw [Pi.smul_apply, hb1, w918559],
          fun x hx => by rw [Pi.smul_apply, hb2 x hx, smul_zero]⟩
      · obtain ⟨u, hu, hb1, hb2⟩ := key ![0, 0, 1] ![0, 1, 0]
        exact ⟨(-1 : C) • u, h.smul_mem _ hu, by rw [Pi.smul_apply, hb1, w668534],
          fun x hx => by rw [Pi.smul_apply, hb2 x hx, smul_zero]⟩
  rw [eq_top_iff]
  intro v _
  rw [← Finset.univ_sum_single v]
  refine h.sum_mem fun b _ => ?_
  obtain ⟨u, hu, hb, hz⟩ := w789401 (Finset.univ.erase b) b (by simp) (v b)
  have e : u = Pi.single b (v b) := by
    funext x
    by_cases hx : x = b
    · subst hx; simp [hb]
    · rw [hz x (by simp [hx]), Pi.single_eq_of_ne hx]
  rw [← e]; exact hu

end Lie

end w786939

theorem w353933 : w211692.S.w736679 := by
  intro C _ _ ι _ h w751357 w713276 hsurj
  classical
  by_contra hcon
  apply w713276
  refine w786939.w698124 h w751357 hsurj fun i k hik => ?_
  by_contra hno
  push_neg at hno
  exact hcon ⟨i, k, hik, w786939.w629950 h w751357 hsurj i k hno⟩

end w211692.S

namespace w211692.S

namespace w786939

section Omega

variable {C K ι : Type} [Field C] [Field K] [CharZero K] [Algebra C K]

theorem w015062 (u : ι → Fin 3 → C) (i : ι) (j : Fin 3) :
    v602423 C K ι u i j = algebraMap C K (u i j) := rfl

theorem w779418 (h3f : w706991) (t l s r : K) : omega (C := C) t l s r 0 = 0 := by
  have e := h3f C K t l s r 1 0 0
  simpa using e

def w805591 (h3f : w706991) (t l s r : ι → K) : Derivation C K K →ₗ[K] (ι → Fin 3 → K) where
  toFun δ := w634516 t l s r δ
  map_add' δ δ' := by
    funext i
    have e := h3f C K (t i) (l i) (s i) (r i) 1 δ δ'
    simpa [w634516] using e
  map_smul' f δ := by
    funext i
    have e := h3f C K (t i) (l i) (s i) (r i) f δ 0
    simpa [w634516, w779418 h3f] using e

theorem w359242 (h3f : w706991) (t l s r : ι → K) (δ : Derivation C K K) :
    w805591 h3f t l s r δ = w634516 t l s r δ := rfl

theorem v757916 (h3f : w706991) (t l s r : ι → K) :
    w039532 C t l s r = LinearMap.range (w805591 (C := C) h3f t l s r) := by
  unfold w039532
  rw [show Set.range (w634516 (C := C) t l s r) = Set.range (w805591 (C := C) h3f t l s r) from rfl,
    ← LinearMap.coe_range, Submodule.span_eq]

theorem w427022 (h3f : w706991) (t l s r : ι → K) (v : ι → Fin 3 → K) :
    v ∈ w039532 C t l s r ↔ ∃ δ : Derivation C K K, w634516 t l s r δ = v := by
  rw [v757916 h3f]; rfl

theorem w608453 (u v : Fin 3 → C) :
    w059037 (fun j => algebraMap C K (u j)) (fun j => algebraMap C K (v j)) =
      fun j => algebraMap C K (w059037 u v j) := by
  funext j; fin_cases j <;> simp [w059037, map_ofNat]

theorem w373398 [Fintype ι] : Submodule.span K (Set.range (v602423 C K ι)) = ⊤ := by
  classical
  rw [eq_top_iff]
  intro v _
  have e : v = ∑ i, ∑ j : Fin 3, v i j • v602423 C K ι (fun a b => if a = i ∧ b = j then (1 : C) else 0) := by
    funext a b
    simp [w015062, Finset.sum_apply, ite_and, apply_ite (algebraMap C K), Finset.sum_ite_eq]
  rw [e]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

theorem w632507 (h3a : w150538) {t l s r : ι → K} {w878712 : Set (Derivation C K K)}
    (hs : Std C K ι t l s r w878712) (D : Derivation C K K) (hD : D ∈ w878712) :
    w634516 t l s r D = 0 := by
  funext i
  obtain ⟨e1, e2, w694113⟩ := hs.w228561 D hD i
  exact h3a C K (t i) (l i) (s i) (r i) D (hs.w246104 i) e1 e2 w694113

end Omega

end w786939

open w786939 in
theorem w290522 (w168410 : w077745) (h3a : w150538) (h3f : w706991) : w724519 := by
  intro C K _ _ _ _ _ _ ι _ t l s r w878712 hs hr hU
  obtain ⟨hfin, hle⟩ := w168410 C K hs.fg
  obtain ⟨D, hD, hD0⟩ := hs.ne
  set ω := w805591 (C := C) h3f t l s r
  have hsurj : LinearMap.range ω = ⊤ := by rw [← v757916 h3f]; exact hU
  have w441061 : LinearMap.ker ω ≠ ⊥ := by
    intro hb
    apply hD0
    have : D ∈ LinearMap.ker ω := w632507 h3a hs D hD
    rw [hb] at this
    exact this
  have hrn := LinearMap.finrank_range_add_finrank_ker ω
  rw [hsurj, finrank_top] at hrn
  have hpos : 0 < Module.finrank K (LinearMap.ker ω) := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    exact w441061 (Submodule.finrank_eq_zero.mp h0)
  have hdim : Module.finrank K (ι → Fin 3 → K) = Fintype.card ι * 3 := by
    simp [Module.finrank_pi_fintype]
  have h1 : ((Module.finrank K (Derivation C K K) : ℕ) : ℕ∞) ≤ 3 * (Fintype.card ι : ℕ∞) :=
    hle.trans hr
  have h2 : Module.finrank K (Derivation C K K) ≤ 3 * Fintype.card ι := by exact_mod_cast h1
  omega

open w786939 in
theorem w824167 (w799314 : w724519) : w999442 := by
  intro C K _ _ _ _ _ _ ι _ t l s r w878712 hs hr htop
  apply w799314 C K ι t l s r w878712 hs hr
  rw [eq_top_iff, ← w373398 (C := C) (K := K) (ι := ι)]
  rw [Submodule.span_le]
  rintro _ ⟨u, rfl⟩
  have : u ∈ v090231 C t l s r := by rw [htop]; trivial
  exact this

open w786939 in
theorem w703760 (w233372 : w111372) (h3f : w706991) : w900207 := by
  intro C K _ _ _ _ _ _ ι _ t l s r w878712 hs u hu v w573381
  have hu' : v602423 C K ι u ∈ w039532 C t l s r := hu
  have hv' : v602423 C K ι v ∈ w039532 C t l s r := w573381
  rw [w427022 h3f] at hu' hv'
  obtain ⟨δ, hδ⟩ := hu'
  obtain ⟨δ', w472162⟩ := hv'
  show v602423 C K ι (w415667 u v) ∈ w039532 C t l s r
  rw [w427022 h3f]
  refine ⟨⁅δ, δ'⁆, ?_⟩
  funext i
  have e := w233372 C K (t i) (l i) (s i) (r i) δ δ' (hs.w246104 i) (hs.w942329 i) (hs.w546127 i)
  have e1 : omega (t i) (l i) (s i) (r i) δ = fun j => algebraMap C K (u i j) :=
    congrFun hδ i
  have e2 : omega (t i) (l i) (s i) (r i) δ' = fun j => algebraMap C K (v i j) :=
    congrFun w472162 i
  show omega (t i) (l i) (s i) (r i) ⁅δ, δ'⁆ = fun j => algebraMap C K (w059037 (u i) (v i) j)
  rw [e, e1, e2, w608453]
  funext j
  simp

end w211692.S

namespace w211692.S

namespace w786939

section Stable

variable {C K ι : Type} [Field C] [Field K] [CharZero K] [Algebra C K]

def w269440 (D : Derivation C K K) (v : ι → Fin 3 → K) : ι → Fin 3 → K := fun i j => D (v i j)

theorem w345165 (h3a : w150538) (w233372 : w111372) (h3f : w706991) {t l s r : ι → K}
    {w878712 : Set (Derivation C K K)} (hs : Std C K ι t l s r w878712) (D : Derivation C K K) (hD : D ∈ w878712)
    (v : ι → Fin 3 → K) (w573381 : v ∈ w039532 C t l s r) : w269440 D v ∈ w039532 C t l s r := by
  rw [w427022 h3f] at w573381 ⊢
  obtain ⟨δ', rfl⟩ := w573381
  refine ⟨⁅D, δ'⁆, ?_⟩
  have h0 := w632507 h3a hs D hD
  funext i
  have e := w233372 C K (t i) (l i) (s i) (r i) D δ' (hs.w246104 i) (hs.w942329 i) (hs.w546127 i)
  have e0 : omega (t i) (l i) (s i) (r i) D = 0 := congrFun h0 i
  show omega (t i) (l i) (s i) (r i) ⁅D, δ'⁆ = fun j => D (omega (t i) (l i) (s i) (r i) δ' j)
  rw [e, e0, w753268]
  funext j
  simp

theorem w937932 (h3a : w150538) (w233372 : w111372) (h3f : w706991) [Fintype ι] {t l s r : ι → K}
    {w878712 : Set (Derivation C K K)} (hs : Std C K ι t l s r w878712) :
    w039532 C t l s r ≤ Submodule.span K (v602423 C K ι '' (v090231 C t l s r : Set (ι → Fin 3 → C))) := by
  classical
  set V := w039532 C t l s r
  set W := Submodule.span K (v602423 C K ι '' (v090231 C t l s r : Set (ι → Fin 3 → C)))
  let supp : (ι → Fin 3 → K) → Finset (ι × Fin 3) :=
    fun v => Finset.univ.filter fun p => v p.1 p.2 ≠ 0
  have w787024 : ∀ v p, p ∈ supp v ↔ v p.1 p.2 ≠ 0 := fun v p => by simp [supp]
  have w651214 : ∀ v : ι → Fin 3 → K, v ≠ 0 → ∃ p, p ∈ supp v := by
    intro v w961853
    by_contra hno
    push_neg at hno
    apply w961853
    funext i j
    by_contra w713276
    exact hno (i, j) ((w787024 v (i, j)).mpr w713276)
  suffices H : ∀ n : ℕ, ∀ v ∈ V, (supp v).card ≤ n → v ∈ W from fun v w573381 => H _ v w573381 le_rfl
  intro n
  induction n with
  | zero =>
    intro v _ hc
    have : v = 0 := by
      by_contra w961853
      obtain ⟨p, hp⟩ := w651214 v w961853
      have := Finset.card_pos.mpr ⟨_, hp⟩
      omega
    rw [this]; exact W.zero_mem
  | succ n ih =>
    intro v w573381 hc
    by_cases hA : ∃ w ∈ V, w ≠ 0 ∧ supp w ⊆ supp v ∧ (supp w).card < (supp v).card
    · obtain ⟨w, hwV, hw0, hws, hwc⟩ := hA
      have w293587 : w ∈ W := ih w hwV (by omega)
      obtain ⟨p, hp⟩ := w651214 w hw0
      have hwp : w p.1 p.2 ≠ 0 := (w787024 w p).mp hp
      set c := v p.1 p.2 / w p.1 p.2 with w215133
      have hv' : v - c • w ∈ V := V.sub_mem w573381 (V.smul_mem c hwV)
      have hsub : supp (v - c • w) ⊆ (supp v).erase p := by
        intro q hq
        rw [w787024] at hq
        rw [Finset.mem_erase]
        refine ⟨?_, ?_⟩
        · intro hqp
          apply hq
          rw [hqp]
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, w215133, div_mul_cancel₀ _ hwp,
            sub_self]
        · rw [w787024]
          intro w008990
          apply hq
          have hwq : w q.1 q.2 = 0 := by
            by_contra w713276
            exact (w787024 v q).mp (hws ((w787024 w q).mpr w713276)) w008990
          simp [w008990, hwq]
      have hcard : (supp (v - c • w)).card ≤ n := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (hws hp)] at h1
        omega
      have := W.add_mem (ih _ hv' hcard) (W.smul_mem c w293587)
      simpa using this
    · by_cases w961853 : v = 0
      · rw [w961853]; exact W.zero_mem
      obtain ⟨p, hp⟩ := w651214 v w961853
      have hvp : v p.1 p.2 ≠ 0 := (w787024 v p).mp hp
      set u := (v p.1 p.2)⁻¹ • v with w428303
      have huV : u ∈ V := V.smul_mem _ w573381
      have w974735 : u p.1 p.2 = 1 := by simp [w428303, hvp]
      have hconst : ∀ D ∈ w878712, w269440 D u = 0 := by
        intro D hD
        by_contra w713276
        have w294994 : supp (w269440 D u) ⊆ supp v := by
          intro q hq
          rw [w787024] at hq
          rw [w787024]
          intro w008990
          apply hq
          simp [w269440, w428303, w008990]
        apply hA
        refine ⟨w269440 D u, w345165 h3a w233372 h3f hs D hD u huV, w713276, w294994, ?_⟩
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset w294994]
        refine ⟨p, hp, ?_⟩
        rw [w787024]
        simp [w269440, w974735]
      have w441061 : ∀ (i : ι) (j : Fin 3), ∃ c : C, algebraMap C K c = u i j := by
        intro i j
        refine hs.ker (u i j) fun D hD => ?_
        have := congrFun (congrFun (hconst D hD) i) j
        simpa [w269440] using this
      choose c hc using w441061
      have hcu : v602423 C K ι c = u := by funext i j; exact hc i j
      have w702812 : c ∈ v090231 C t l s r := by
        show v602423 C K ι c ∈ V
        rw [hcu]; exact huV
      have hvu : v = v p.1 p.2 • v602423 C K ι c := by
        rw [hcu, w428303, smul_smul, mul_inv_cancel₀ hvp, one_smul]
      rw [hvu]
      exact W.smul_mem _ (Submodule.subset_span ⟨c, w702812, rfl⟩)

end Stable

end w786939

open w786939 in
theorem w533934 (h3a : w150538) (w233372 : w111372) (h3f : w706991) : w548991 := by
  intro C K _ _ _ _ _ _ ι _ t l s r w878712 hs
  apply le_antisymm
  · exact w937932 h3a w233372 h3f hs
  · rw [Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    exact hu

end w211692.S

namespace w211692.S

namespace w786939

section w759439

open Matrix

variable {C K : Type} [Field C] [Field K] [CharZero K] [Algebra C K]

theorem w700398 (p p' q : Fin 3 → K) : w059037 (p + p') q = w059037 p q + w059037 p' q := by
  funext j; fin_cases j <;> simp [w059037] <;> ring

theorem w205141 (c : K) (p q : Fin 3 → K) : w059037 (c • p) q = c • w059037 p q := by
  funext j; fin_cases j <;> simp [w059037] <;> ring

theorem w511790 (p q q' : Fin 3 → K) : w059037 p (q + q') = w059037 p q + w059037 p q' := by
  funext j; fin_cases j <;> simp [w059037] <;> ring

theorem w620302 (c : K) (p q : Fin 3 → K) : w059037 p (c • q) = c • w059037 p q := by
  funext j; fin_cases j <;> simp [w059037] <;> ring

def w321499 : (Fin 3 → K) →ₗ[K] (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
  LinearMap.mk₂ K w059037 w700398 w205141 w511790 w620302

theorem w293537 (p q : Fin 3 → K) : w321499 p q = w059037 p q := rfl

noncomputable def w056688 (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) : Matrix (Fin 3) (Fin 3) K :=
  (LinearMap.toMatrix' θ.toLinearMap).map (algebraMap C K)

theorem w466925 (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) (q : Fin 3 → C) :
    w056688 (K := K) θ *ᵥ (fun j => algebraMap C K (q j)) = fun j => algebraMap C K (θ q j) := by
  funext j
  show ((LinearMap.toMatrix' θ.toLinearMap).map (algebraMap C K) *ᵥ (algebraMap C K ∘ q)) j = _
  rw [← RingHom.map_mulVec, LinearMap.toMatrix'_mulVec]
  rfl

theorem w990531 (a : Fin 3) :
    (Pi.single a (1 : K) : Fin 3 → K) = fun j => algebraMap C K ((Pi.single a (1 : C) : Fin 3 → C) j) := by
  funext j
  by_cases h : j = a
  · subst h; simp
  · simp [Pi.single_apply, h]

theorem w493091 (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) (hθ : ∀ p q, θ (w059037 p q) = w059037 (θ p) (θ q))
    (p q : Fin 3 → K) : w059037 (w056688 θ *ᵥ p) (w056688 θ *ᵥ q) = w056688 θ *ᵥ w059037 p q := by
  have key : (w321499 (K := K)).compl₁₂ (w056688 (K := K) θ).mulVecLin (w056688 (K := K) θ).mulVecLin =
      (w321499 (K := K)).compr₂ (w056688 (K := K) θ).mulVecLin := by
    refine LinearMap.ext_basis (Pi.basisFun K (Fin 3)) (Pi.basisFun K (Fin 3)) fun a b => ?_
    simp only [LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, Matrix.mulVecLin_apply,
      Pi.basisFun_apply, w293537]
    rw [w990531 (C := C) a, w990531 (C := C) b, w466925, w466925, w608453,
      w608453, w466925, hθ]
  have := LinearMap.congr_fun₂ key p q
  simpa only [LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, Matrix.mulVecLin_apply,
    w293537] using this

theorem w037388 (p x : Fin 3 → K) : w773585 p *ᵥ x = w059037 p x := by
  funext j
  fin_cases j <;> simp [w773585, w059037, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem w333101 (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) (hθ : ∀ p q, θ (w059037 p q) = w059037 (θ p) (θ q))
    (q : Fin 3 → K) : w773585 (w056688 θ *ᵥ q) * w056688 θ = w056688 θ * w773585 q := by
  rw [Matrix.ext_iff_mulVec]
  intro x
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, w037388, w037388, w493091 θ hθ]

theorem w398519 (δ : Derivation C K K) (X Y : Matrix (Fin 3) (Fin 3) K) :
    (X * Y).map δ = X.map δ * Y + X * Y.map δ := by
  ext a b
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz,
    smul_eq_mul]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => by ring

theorem w948832 (δ : Derivation C K K) (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) :
    (w056688 (K := K) θ).map δ = 0 := by
  ext a b
  simp [w056688]

theorem w902721 (δ : Derivation C K K) : (1 : Matrix (Fin 3) (Fin 3) K).map δ = 0 := by
  ext a b
  by_cases h : a = b <;> simp [h]

noncomputable def w511702 {ι : Type} (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) (t s r : ι → K) (i k : ι) :
    Matrix (Fin 3) (Fin 3) K :=
  w320233 (t k) (s k) (r k) * w056688 θ * (w320233 (t i) (s i) (r i))⁻¹

theorem w669184 (w300559 : w972810) (w508974 : w298171) {ι : Type} [Fintype ι] {t l s r : ι → K}
    {w878712 : Set (Derivation C K K)} (hs : Std C K ι t l s r w878712)
    (hU : w039532 C t l s r = Submodule.span K (v602423 C K ι '' (v090231 C t l s r : Set (ι → Fin 3 → C))))
    (i k : ι) (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) (hθ : ∀ p q, θ (w059037 p q) = w059037 (θ p) (θ q))
    (w826368 : ∀ u ∈ v090231 C t l s r, u k = θ (u i)) (δ : Derivation C K K) :
    (w511702 θ t s r i k).map δ =
      δ (l k) • (w733392.M.w934579 (l k) * w511702 θ t s r i k) - δ (l i) • (w511702 θ t s r i k * w733392.M.w934579 (l i)) := by
  have w831488 : ∀ v ∈ w039532 C t l s r, v k = w056688 θ *ᵥ v i := by
    intro v w573381
    rw [hU] at w573381
    induction w573381 using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, hu, rfl⟩ := hx
      show (fun j => algebraMap C K (u k j)) = w056688 θ *ᵥ (fun j => algebraMap C K (u i j))
      rw [w826368 u hu, w466925]
    | zero => simp
    | add x y _ _ hx hy => rw [Pi.add_apply, Pi.add_apply, hx, hy, Matrix.mulVec_add]
    | smul a x _ hx => rw [Pi.smul_apply, Pi.smul_apply, hx, Matrix.mulVec_smul]
  have w850858 : omega (t k) (l k) (s k) (r k) δ = w056688 θ *ᵥ omega (t i) (l i) (s i) (r i) δ :=
    w831488 _ (Submodule.subset_span ⟨δ, rfl⟩)
  have w557112 : IsUnit (w320233 (t i) (s i) (r i)).det := by
    rw [w300559 K (t i) (s i) (r i) (hs.w246104 i)]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hMN := Matrix.mul_nonsing_inv _ w557112
  have hNM := Matrix.nonsing_inv_mul _ w557112
  set Mi := w320233 (t i) (s i) (r i) with w483325
  set w704268 := w320233 (t k) (s k) (r k) with hMk
  set w539071 := Mi⁻¹ with w451192
  set w385834 := w056688 (K := K) θ with w112154
  have w070265 : w539071.map δ = -(w539071 * (Mi.map δ * w539071)) := by
    have e := w398519 δ Mi w539071
    rw [hMN, w902721] at e
    have e2 : w539071 * (Mi.map δ * w539071 + Mi * w539071.map δ) = 0 := by rw [← e, Matrix.mul_zero]
    rw [Matrix.mul_add, ← Matrix.mul_assoc w539071 Mi, hNM, Matrix.one_mul] at e2
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact e2
  have hi := w508974 C K (t i) (l i) (s i) (r i) δ (hs.w246104 i) (hs.w942329 i) (hs.w546127 i)
  have hk := w508974 C K (t k) (l k) (s k) (r k) δ (hs.w246104 k) (hs.w942329 k) (hs.w546127 k)
  rw [w850858] at hk
  rw [← w483325] at hi
  rw [← hMk] at hk
  have hcomm := w333101 θ hθ (omega (t i) (l i) (s i) (r i) δ)
  have hcomm' : ∀ X : Matrix (Fin 3) (Fin 3) K,
      w773585 (w385834 *ᵥ omega (t i) (l i) (s i) (r i) δ) * (w385834 * X) =
        w385834 * (w773585 (omega (t i) (l i) (s i) (r i) δ) * X) := by
    intro X; rw [← Matrix.mul_assoc, hcomm, Matrix.mul_assoc]
  have w151861 : ∀ X : Matrix (Fin 3) (Fin 3) K, w539071 * (Mi * X) = X := by
    intro X; rw [← Matrix.mul_assoc, hNM, Matrix.one_mul]
  show (w704268 * w385834 * w539071).map δ = δ (l k) • (w733392.M.w934579 (l k) * (w704268 * w385834 * w539071)) -
    δ (l i) • (w704268 * w385834 * w539071 * w733392.M.w934579 (l i))
  rw [w398519, w398519, w948832, w070265, hk, hi]
  simp only [Matrix.mul_zero, add_zero, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_assoc, Matrix.mul_neg, hcomm', w151861, hMN, Matrix.mul_one]
  abel

end w759439

end w786939

end w211692.S

namespace w211692.S

namespace w786939

section w769996

open Matrix

theorem w635343 {C L K : Type} [Field C] [Field L] [Field K] [Algebra C L] [Algebra C K]
    [Algebra L K] [IsScalarTower C L K] (h : (⊤ : IntermediateField C K).FG) :
    (⊤ : IntermediateField L K).FG := by
  haveI : Algebra.EssFiniteType C K := IntermediateField.fg_top_iff.mp h
  haveI : Algebra.EssFiniteType L K := Algebra.EssFiniteType.of_comp C L K
  exact IntermediateField.fg_top L K

theorem w864572 {L K : Type} [Field L] [Field K] [Algebra L K]
    (hfg : (⊤ : IntermediateField L K).FG) (halg : Algebra.IsAlgebraic L K) : Module.Finite L K := by
  obtain ⟨T, hT⟩ := hfg
  haveI : FiniteDimensional L (IntermediateField.adjoin L (T : Set K)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (halg.isAlgebraic x).isIntegral
  exact Module.Finite.equiv
    ((IntermediateField.equivOfEq hT).trans IntermediateField.topEquiv).toLinearEquiv

theorem w901873 {C K : Type} [Field C] [Field K] [Algebra C K] {w927159 : IntermediateField C K}
    (w926895 : IntermediateField C K) (L' : IntermediateField w927159 K) (hle : ∀ y ∈ w926895, y ∈ L')
    [Algebra.IsAlgebraic w926895 K] : Algebra.IsAlgebraic L' K := by
  let f : w926895 →+* L' :=
    { toFun := fun y => ⟨y.1, hle y.1 y.2⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  letI : Algebra w926895 L' := f.toAlgebra
  haveI : IsScalarTower w926895 L' K := IsScalarTower.of_algebraMap_eq fun y => rfl
  exact Algebra.IsAlgebraic.extendScalars (R := w926895)
    (fun a b hab => Subtype.ext (congrArg Subtype.val hab :))

theorem w296532 {C K : Type} [Field C] [Field K] [Algebra C K]
    (hfg : (⊤ : IntermediateField C K).FG) (A : Set K) (hA : AlgebraicIndepOn C id A) (x : K)
    (hx : x ∈ A) :
    ∃ w927159 : IntermediateField C K, A \ {x} ⊆ w927159 ∧ Transcendental w927159 x ∧
      Module.Finite (IntermediateField.adjoin w927159 {x}) K ∧ (⊤ : IntermediateField w927159 K).FG := by
  obtain ⟨B, hAB, hB⟩ := exists_isTranscendenceBasis_superset hA
  have hxB : x ∈ B := hAB hx
  refine ⟨IntermediateField.adjoin C (B \ {x}), ?_, ?_, ?_, w635343 hfg⟩
  · exact fun y hy => IntermediateField.subset_adjoin C _ ⟨hAB hy.1, hy.2⟩
  · rw [IntermediateField.transcendental_adjoin_iff]
    have h1 := hB.1.transcendental_adjoin (s := {b : B | b.1 ≠ x}) (i := ⟨x, hxB⟩) (by simp)
    have w181343 : (Subtype.val '' {b : B | b.1 ≠ x} : Set K) = B \ {x} := by
      ext y
      constructor
      · rintro ⟨b, hb, rfl⟩; exact ⟨b.2, hb⟩
      · rintro ⟨w310462, hyx⟩; exact ⟨⟨y, w310462⟩, hyx, rfl⟩
    rw [w181343] at h1
    exact h1
  · set w927159 := IntermediateField.adjoin C (B \ {x})
    set L' := IntermediateField.adjoin w927159 ({x} : Set K)
    haveI : Algebra.IsAlgebraic (IntermediateField.adjoin C B) K := by
      have := hB.isAlgebraic_field
      rwa [Subtype.range_coe] at this
    have hle : ∀ y ∈ IntermediateField.adjoin C B, y ∈ L' := by
      intro y hy
      have : y ∈ L'.restrictScalars C := by
        rw [IntermediateField.adjoin_adjoin_left]
        exact IntermediateField.adjoin.mono C _ _ (Set.subset_sdiff_union _ _) hy
      exact this
    haveI := w901873 (IntermediateField.adjoin C B) L' hle
    exact w864572 (w635343 (L := L') (w635343 (L := w927159) hfg)) inferInstance

theorem w268032 (w984677 : w175782) {C K : Type} [Field C] [Field K] [CharZero K] [Algebra C K]
    (hfg : (⊤ : IntermediateField C K).FG) (A : Set K) (hA : AlgebraicIndepOn C id A) (x : K)
    (hx : x ∈ A) (h0 : x ≠ 0) (h1 : x ≠ 1) :
    ∃ (w927159 : IntermediateField C K) (_ : CharZero w927159) (w396367 : Derivation w927159 K K),
      (∀ y ∈ A, y ≠ x → w396367 y = 0) ∧ w396367 x = 1 ∧ w733392.M.w192698 x w396367 x := by
  obtain ⟨w927159, hsub, w592256, hfin, hfg'⟩ := w296532 hfg A hA x hx
  haveI hcz : CharZero w927159 :=
    ⟨fun a b hab => Nat.cast_injective (R := K) (by simpa using congrArg Subtype.val hab)⟩
  obtain ⟨w396367, w223204⟩ := w984677 w927159 K hfg' x w592256
  refine ⟨w927159, hcz, w396367, fun y hy hyx => ?_, w223204, w592256, hfin, by rw [w223204]; exact one_ne_zero, h0, h1⟩
  have hyk : y ∈ w927159 := hsub ⟨hy, hyx⟩
  have := w396367.map_algebraMap ⟨y, hyk⟩
  simpa using this

theorem w556112 {C K : Type} [Field C] [Field K] [Algebra C K] (a b : K)
    (h : a ≠ b → ¬ AlgebraicIndepOn C id ({a, b} : Set K)) : v857391 C ({a, b} : Set K) ≤ 1 := by
  by_cases hab : a = b
  · subst hab
    rw [Set.pair_eq_singleton]
    exact (Matroid.eRk_le_encard _ _).trans (by simp)
  · have hfin : ({a, b} : Set K).Finite := Set.toFinite _
    have hni : ¬ (AlgebraicIndependent.matroid C K).Indep {a, b} := h hab
    rw [Matroid.indep_iff_eRk_eq_encard_of_finite hfin, Set.encard_pair hab] at hni
    have hle : v857391 C ({a, b} : Set K) ≤ 2 :=
      (Matroid.eRk_le_encard _ _).trans_eq (Set.encard_pair hab)
    have hlt : v857391 C ({a, b} : Set K) < 2 := lt_of_le_of_ne hle hni
    rwa [← one_add_one_eq_two, ENat.lt_add_one_iff ENat.one_ne_top] at hlt

end w769996

end w786939

end w211692.S

namespace w211692.S

namespace w786939

section w524422

open Matrix

variable {C K : Type} [Field C] [Field K] [CharZero K] [Algebra C K]

theorem w976262 (t s r : K) (y : Fin 3 → K) :
    (w320233 t s r *ᵥ y) 0 = (y 0 + t * y 1 + t ^ 2 * y 2) / s := by
  simp [w320233, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

theorem w176041 (w300559 : w972810) (w658379 : w785754) {ι : Type} (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C))
    (t s r : ι → K) (i k : ι) (hsi : s i ≠ 0) :
    w511702 θ t s r i k 0 2 =
      (s i)⁻¹ * (w320233 (t k) (s k) (r k) *ᵥ (w056688 θ *ᵥ ![t i ^ 2, -2 * t i, 1])) 0 := by
  have w557112 : IsUnit (w320233 (t i) (s i) (r i)).det := by
    rw [w300559 K (t i) (s i) (r i) hsi]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hNM := Matrix.nonsing_inv_mul _ w557112
  have hw := w658379 K (t i) (s i) (r i) hsi
  have hN : (w320233 (t i) (s i) (r i))⁻¹ *ᵥ ![0, 0, 1] = (s i)⁻¹ • ![t i ^ 2, -2 * t i, 1] := by
    have h1 : (w320233 (t i) (s i) (r i))⁻¹ *ᵥ ![0, 0, s i] = ![t i ^ 2, -2 * t i, 1] := by
      rw [← hw]
      unfold w330925
      rw [Matrix.mulVec_mulVec, hNM, Matrix.one_mulVec]
    have w694113 : (![0, 0, 1] : Fin 3 → K) = (s i)⁻¹ • ![0, 0, s i] := by
      funext j; fin_cases j <;> simp [hsi]
    rw [w694113, Matrix.mulVec_smul, h1]
  have hcol : w511702 θ t s r i k 0 2 = (w511702 θ t s r i k *ᵥ ![0, 0, 1]) 0 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [hcol, w511702, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hN, Matrix.mulVec_smul,
    Matrix.mulVec_smul]
  simp only [Pi.smul_apply, smul_eq_mul]

theorem w324855 : (Pi.single 0 (1 : C) : Fin 3 → C) ≠ 0 := by
  intro h
  have := congrFun h 0
  simp at this

theorem w716708 (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) (j : Fin 3) :
    LinearMap.toMatrix' θ.toLinearMap j 0 = θ (Pi.single 0 (1 : C) : Fin 3 → C) j := by
  rw [LinearMap.toMatrix'_apply]
  rfl

theorem w076195 (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) (w109547 w420966 : K) (w256465 : Transcendental C w420966)
    (w713276 : w109547 ≠ w420966)
    (hrel : (w056688 θ *ᵥ ![w109547 ^ 2, -2 * w109547, 1]) 0 + w420966 * (w056688 θ *ᵥ ![w109547 ^ 2, -2 * w109547, 1]) 1 +
      w420966 ^ 2 * (w056688 θ *ᵥ ![w109547 ^ 2, -2 * w109547, 1]) 2 = 0) :
    ¬ AlgebraicIndepOn C id ({w109547, w420966} : Set K) := by
  intro hind
  have hnot : w109547 ∉ ({w420966} : Set K) := w713276
  obtain ⟨_, w592256⟩ := (AlgebraicIndepOn.insert_iff hnot).mp hind
  rw [Set.image_id] at w592256
  let φ : Fin 3 → K := fun a => w056688 θ 0 a + w420966 * w056688 θ 1 a + w420966 ^ 2 * w056688 θ 2 a
  have hmem : ∀ (j a : Fin 3), w056688 (K := K) θ j a ∈ Algebra.adjoin C ({w420966} : Set K) :=
    fun j a => Subalgebra.algebraMap_mem _ _
  have w376781 : w420966 ∈ Algebra.adjoin C ({w420966} : Set K) := Algebra.subset_adjoin rfl
  have w905221 : ∀ a, φ a ∈ Algebra.adjoin C ({w420966} : Set K) := fun a =>
    add_mem (add_mem (hmem 0 a) (mul_mem w376781 (hmem 1 a))) (mul_mem (pow_mem w376781 2) (hmem 2 a))
  have w881007 : φ 0 * w109547 ^ 2 + (-2 * φ 1) * w109547 + φ 2 = 0 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hrel
    simp only [φ]
    linear_combination hrel
  let b : Fin 3 → K := ![φ 0, -(φ 1 + φ 1), φ 2]
  have w598188 : ∀ j, b j ∈ Algebra.adjoin C ({w420966} : Set K) := by
    intro j
    fin_cases j
    · exact w905221 0
    · exact neg_mem (add_mem (w905221 1) (w905221 1))
    · exact w905221 2
  let a : Fin 3 → Algebra.adjoin C ({w420966} : Set K) := fun j => ⟨b j, w598188 j⟩
  let p : Polynomial (Algebra.adjoin C ({w420966} : Set K)) :=
    Polynomial.C (a 0) * Polynomial.X ^ 2 + Polynomial.C (a 1) * Polynomial.X +
      Polynomial.C (a 2)
  have hp2 : p.coeff 2 = a 0 := by
    simp [p, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  have ha0 : a 0 ≠ 0 := by
    intro h0
    have w018247 : φ 0 = 0 := congrArg Subtype.val h0
    set Θ := LinearMap.toMatrix' θ.toLinearMap with hΘ
    let q : Polynomial C := Polynomial.C (Θ 0 0) + Polynomial.C (Θ 1 0) * Polynomial.X +
      Polynomial.C (Θ 2 0) * Polynomial.X ^ 2
    have hq : Polynomial.aeval w420966 q = φ 0 := by
      simp [q, φ, w056688, hΘ]
      ring
    have w190203 : q = 0 := by
      by_contra w190203
      exact w256465 ⟨q, w190203, hq.trans w018247⟩
    have c0 : Θ 0 0 = 0 := by
      have := congrArg (fun f => Polynomial.coeff f 0) w190203
      simpa [q, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] using this
    have c1 : Θ 1 0 = 0 := by
      have := congrArg (fun f => Polynomial.coeff f 1) w190203
      simpa [q, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] using this
    have c2 : Θ 2 0 = 0 := by
      have := congrArg (fun f => Polynomial.coeff f 2) w190203
      simpa [q, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] using this
    apply w324855 (C := C)
    apply θ.injective
    rw [map_zero]
    funext j
    fin_cases j
    · rw [← w716708]; exact c0
    · rw [← w716708]; exact c1
    · rw [← w716708]; exact c2
  have hp0 : p ≠ 0 := fun h => ha0 (by rw [← hp2, h, Polynomial.coeff_zero])
  have heval : Polynomial.aeval w109547 p = 0 := by
    simp only [p, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_pow,
      Subalgebra.algebraMap_eq]
    change φ 0 * w109547 ^ 2 + -(φ 1 + φ 1) * w109547 + φ 2 = 0
    linear_combination w881007
  exact w592256 ⟨p, hp0, heval⟩

theorem w928584 (θ : (Fin 3 → C) ≃ₗ[C] (Fin 3 → C)) : w056688 (K := K) θ ≠ 0 := by
  intro h
  have e := w466925 (K := K) θ (Pi.single 0 (1 : C) : Fin 3 → C)
  rw [h, Matrix.zero_mulVec] at e
  apply w324855 (C := C)
  apply θ.injective
  rw [map_zero]
  funext j
  have := congrFun e j
  simp only [Pi.zero_apply] at this
  exact (algebraMap C K).injective (by rw [← this, Pi.zero_apply, map_zero])

end w524422

end w786939

open w786939 Matrix in
theorem w017440 (w984677 : w175782) (w300559 : w972810) (w658379 : w785754) (w508974 : w298171) : w526792 := by
  intro C K _ _ _ _ _ _ ι _ t l s r w878712 hs hU i k _ θ hθ w826368
  classical
  have w197245 := w669184 w300559 w508974 hs hU i k θ hθ w826368
  have w217397 : AlgebraicIndepOn C id ({l i} : Set K) :=
    (algebraicIndependent_singleton_iff (⟨l i, rfl⟩ : ({l i} : Set K))).mpr (hs.w795553 i)
  constructor
  · apply w556112
    intro htne hind
    obtain ⟨w927159, _, w396367, _, _, w181343⟩ :=
      w268032 w984677 hs.fg {l i} w217397 (l i) rfl (hs.w942329 i) (hs.w546127 i)
    have hM2 := w733392.M.w917723 w927159 K (l i) w396367 (l i) (l k) w181343 (hs.w942329 k) (hs.w546127 k)
      (w511702 θ t s r i k) (w197245 (w396367.restrictScalars C))
    rw [w176041 w300559 w658379 θ t s r i k (hs.w246104 i), w976262] at hM2
    have hrel := (mul_eq_zero.mp hM2).resolve_left (inv_ne_zero (hs.w246104 i))
    have w881007 := (div_eq_zero_iff.mp hrel).resolve_right (hs.w246104 k)
    exact w076195 θ (t i) (t k) (hs.w885832 k) htne w881007 hind
  · apply w556112
    intro w491568 hind
    obtain ⟨w927159, _, w396367, w225853, w719958, w181343⟩ :=
      w268032 w984677 hs.fg {l i, l k} hind (l k) (by simp) (hs.w942329 k) (hs.w546127 k)
    have hli : w396367 (l i) = 0 := w225853 (l i) (by simp) w491568
    have hE := w197245 (w396367.restrictScalars C)
    simp only [Derivation.restrictScalars_apply, hli, w719958, zero_smul, sub_zero, one_smul,
      Derivation.coe_restrictScalars] at hE
    have hMk : IsUnit (w320233 (t k) (s k) (r k)).det := by
      rw [w300559 K (t k) (s k) (r k) (hs.w246104 k)]
      exact isUnit_iff_ne_zero.mpr (by norm_num)
    have w483325 : IsUnit (w320233 (t i) (s i) (r i)).det := by
      rw [w300559 K (t i) (s i) (r i) (hs.w246104 i)]
      exact isUnit_iff_ne_zero.mpr (by norm_num)
    obtain ⟨c, hc⟩ : ∃ c, (fun a => w511702 θ t s r i k a c) ≠ 0 := by
      by_contra w264725
      push_neg at w264725
      have w358223 : w511702 θ t s r i k = 0 := by
        ext a c
        exact congrFun (w264725 c) a
      apply w928584 (K := K) θ
      have e : (w320233 (t k) (s k) (r k))⁻¹ * w511702 θ t s r i k * w320233 (t i) (s i) (r i) =
          w056688 θ := by
        rw [w511702, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hMk,
          Matrix.one_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ w483325, Matrix.mul_one]
      rw [← e, w358223, Matrix.mul_zero, Matrix.zero_mul]
    apply w733392.M.w327705 w927159 K (l k) w396367 (l k) w181343 _ hc
    apply Matrix.det_eq_zero_of_column_eq_zero 1
    intro a
    have e := congrFun (congrFun hE a) c
    simp only [Matrix.map_apply] at e
    show w396367 (w511702 θ t s r i k a c) -
      w396367 (l k) * (w733392.M.w934579 (l k) *ᵥ fun a => w511702 θ t s r i k a c) a = 0
    rw [e, w719958, one_mul, Matrix.mul_apply]
    simp [Matrix.mulVec, dotProduct]

end w211692.S

namespace w211692.S

namespace w786939

section w672972

open Matrix

theorem w549573 {R : Type} [CommRing R] (p : Fin 3 → R) : w059037 p p = 0 := by
  funext j; fin_cases j <;> simp [w059037] <;> ring

theorem w039057 {R : Type} [CommRing R] (a b c d : R) (x y : Fin 3 → R) :
    w059037 (a • x + b • y) (c • x + d • y) = (a * d - b * c) • w059037 x y := by
  funext j; fin_cases j <;> simp [w059037] <;> ring

theorem w441759 {R : Type} [CommRing R] (c : R) (p q : Fin 3 → R) : w059037 (c • p) q = c • w059037 p q := by
  funext j; fin_cases j <;> simp [w059037] <;> ring

theorem w501931 {R : Type} [CommRing R] (c : R) (p q : Fin 3 → R) : w059037 p (c • q) = c • w059037 p q := by
  funext j; fin_cases j <;> simp [w059037] <;> ring

theorem w108746 {C : Type} [Field C] (P : Submodule C (Fin 3 → C)) (hP : P ≠ ⊤)
    (w751357 : ∀ p ∈ P, ∀ p' ∈ P, w059037 p p' ∈ P) :
    ∃ q : Fin 3 → C, q ≠ 0 ∧ ∀ p ∈ P, ∃ c : C, w059037 p q = c • q := by
  classical
  by_cases hab : ∀ p ∈ P, ∀ p' ∈ P, w059037 p p' = 0
  · by_cases h0 : P = ⊥
    · refine ⟨Pi.single 0 1, fun h => by simpa using congrFun h 0, fun p hp => ⟨0, ?_⟩⟩
      rw [h0, Submodule.mem_bot] at hp
      subst hp
      funext j; fin_cases j <;> simp [w059037]
    · obtain ⟨q, hq, w190203⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
      exact ⟨q, w190203, fun p hp => ⟨0, by rw [hab p hp q hq, zero_smul]⟩⟩
  · push_neg at hab
    obtain ⟨p1, hp1, p2, hp2, hq⟩ := hab
    have hli : LinearIndependent C ![p1, p2] := by
      rw [LinearIndependent.pair_iff]
      intro a b w110892
      by_contra w713276
      apply hq
      rcases not_and_or.mp w713276 with ha | hb
      · have e : p1 = (-(b / a)) • p2 := by
          have : a • p1 = -(b • p2) := eq_neg_of_add_eq_zero_left w110892
          rw [neg_smul, div_eq_inv_mul, mul_smul, ← smul_neg, ← this, smul_smul,
            inv_mul_cancel₀ ha, one_smul]
        rw [e, w441759, w549573, smul_zero]
      · have e : p2 = (-(a / b)) • p1 := by
          have : b • p2 = -(a • p1) := eq_neg_of_add_eq_zero_right w110892
          rw [neg_smul, div_eq_inv_mul, mul_smul, ← smul_neg, ← this, smul_smul,
            inv_mul_cancel₀ hb, one_smul]
        rw [e, w501931, w549573, smul_zero]
    have hle : Submodule.span C (Set.range ![p1, p2]) ≤ P := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      fin_cases j
      · exact hp1
      · exact hp2
    have hfr : Module.finrank C (Submodule.span C (Set.range ![p1, p2])) = 2 := by
      rw [finrank_span_eq_card hli]; simp
    have hlt : Module.finrank C P < 3 := by
      have := Submodule.finrank_lt hP
      simpa using this
    have heq : Submodule.span C (Set.range ![p1, p2]) = P :=
      Submodule.eq_of_le_of_finrank_le hle (by omega)
    have hmem : ∀ p ∈ P, ∃ a b : C, p = a • p1 + b • p2 := by
      intro p hp
      rw [← heq, Submodule.mem_span_range_iff_exists_fun] at hp
      obtain ⟨c, hc⟩ := hp
      refine ⟨c 0, c 1, ?_⟩
      rw [← hc, Fin.sum_univ_two]
      rfl
    obtain ⟨c, d, hcd⟩ := hmem _ (w751357 p1 hp1 p2 hp2)
    refine ⟨w059037 p1 p2, hq, fun p hp => ?_⟩
    obtain ⟨a, b, hab⟩ := hmem p hp
    refine ⟨a * d - b * c, ?_⟩
    conv_lhs => rw [hab, hcd]
    rw [w039057]

variable {C K : Type} [Field C] [Field K] [CharZero K] [Algebra C K]

theorem w003681 (δ : Derivation C K K) (M : Matrix (Fin 3) (Fin 3) K) (q : Fin 3 → C) :
    (fun a => δ ((M *ᵥ fun j => algebraMap C K (q j)) a)) =
      M.map δ *ᵥ fun j => algebraMap C K (q j) := by
  funext a
  simp [Matrix.mulVec, dotProduct, map_sum, Derivation.leibniz, mul_comm]

end w672972

end w786939

open w786939 Matrix in
theorem w038437 (w984677 : w175782) (w300559 : w972810) (w508974 : w298171) (w718466 : w900207) : w672972 := by
  intro C K _ _ _ _ _ _ ι _ t l s r w878712 hs hU i q
  classical
  by_contra hno
  push_neg at hno
  set P := (v090231 C t l s r).map (LinearMap.proj i)
  have hP : P ≠ ⊤ := by
    intro htop
    have : q ∈ P := by rw [htop]; trivial
    obtain ⟨h, hh, hhi⟩ := Submodule.mem_map.mp this
    exact hno h hh hhi
  have w242159 : ∀ p ∈ P, ∀ p' ∈ P, w059037 p p' ∈ P := by
    intro p hp p' hp'
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hp
    obtain ⟨v, w573381, rfl⟩ := Submodule.mem_map.mp hp'
    exact Submodule.mem_map.mpr ⟨w415667 u v, w718466 C K ι t l s r w878712 hs u hu v w573381, rfl⟩
  obtain ⟨q0, w190203, hnorm⟩ := w108746 P hP w242159
  set Q : Fin 3 → K := fun j => algebraMap C K (q0 j) with hQ
  have w855606 : ∀ v ∈ w039532 C t l s r, ∃ c : K, w059037 (v i) Q = c • Q := by
    intro v w573381
    rw [hU] at w573381
    induction w573381 using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, hu, rfl⟩ := hx
      obtain ⟨c, hc⟩ := hnorm (u i) (Submodule.mem_map.mpr ⟨u, hu, rfl⟩)
      refine ⟨algebraMap C K c, ?_⟩
      show w059037 (fun j => algebraMap C K (u i j)) Q = _
      rw [hQ, w608453, hc]
      funext j
      simp
    | zero => exact ⟨0, by rw [Pi.zero_apply, w753268, zero_smul]⟩
    | add x y _ _ hx hy =>
      obtain ⟨c1, h1⟩ := hx
      obtain ⟨c2, h2⟩ := hy
      exact ⟨c1 + c2, by rw [Pi.add_apply, w700398, h1, h2, add_smul]⟩
    | smul a x _ hx =>
      obtain ⟨c1, h1⟩ := hx
      exact ⟨a * c1, by rw [Pi.smul_apply, w205141, h1, smul_smul]⟩
  have w217397 : AlgebraicIndepOn C id ({l i} : Set K) :=
    (algebraicIndependent_singleton_iff (⟨l i, rfl⟩ : ({l i} : Set K))).mpr (hs.w795553 i)
  obtain ⟨w927159, _, w396367, _, w719958, w181343⟩ :=
    w268032 w984677 hs.fg {l i} w217397 (l i) rfl (hs.w942329 i) (hs.w546127 i)
  set δ := w396367.restrictScalars C
  obtain ⟨c, hc⟩ := w855606 (w634516 t l s r δ) (Submodule.subset_span ⟨δ, rfl⟩)
  set M := w320233 (t i) (s i) (r i)
  set n := M *ᵥ Q
  have w557112 : IsUnit M.det := by
    rw [w300559 K (t i) (s i) (r i) (hs.w246104 i)]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have w143865 : n ≠ 0 := by
    intro h0
    apply w190203
    have : Q = 0 := by
      rw [← Matrix.one_mulVec Q, ← Matrix.nonsing_inv_mul _ w557112, ← Matrix.mulVec_mulVec]
      show M⁻¹ *ᵥ n = 0
      rw [h0, Matrix.mulVec_zero]
    funext j
    exact (algebraMap C K).injective (by rw [Pi.zero_apply, map_zero]; exact congrFun this j)
  have hdn : (fun a => w396367 (n a)) = w733392.M.w934579 (l i) *ᵥ n + c • n := by
    have e1 := w003681 δ M q0
    have e2 := w508974 C K (t i) (l i) (s i) (r i) δ (hs.w246104 i) (hs.w942329 i) (hs.w546127 i)
    have w982584 : δ (l i) = 1 := w719958
    change (fun a => δ (n a)) = _
    rw [e1, e2, w982584, one_smul, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      w037388]
    have hω : w634516 t l s r δ i = omega (t i) (l i) (s i) (r i) δ := rfl
    rw [← hω, hc, Matrix.mulVec_smul]
  have hcol : ∀ a, w733392.M.w268184 w396367 (l i) n a 1 = c * w733392.M.w268184 w396367 (l i) n a 0 := by
    intro a
    show w396367 (n a) - w396367 (l i) * (w733392.M.w934579 (l i) *ᵥ n) a = c * n a
    rw [congrFun hdn a, w719958]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  apply w733392.M.w327705 w927159 K (l i) w396367 (l i) w181343 n w143865
  rw [Matrix.det_fin_three, hcol 0, hcol 1, hcol 2]
  ring

end w211692.S
