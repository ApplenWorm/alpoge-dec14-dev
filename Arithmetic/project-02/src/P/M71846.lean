import P.M80082

open scoped BigOperators
noncomputable section
namespace w439130.Flat.v033979
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w906888
open w357961.w080701 (w702044)

namespace w466060

variable {p : ℕ} [Fact p.Prime] {ι : Type}

def w057773 (l : ι) : v973332 (fun _ : ι => 2) := ⟨(l, 0), by norm_num⟩

theorem w673523 : Function.Injective (w057773 : ι → v973332 (fun _ : ι => 2)) := fun l l' h => by
  simpa [w057773] using congrArg (fun v : v973332 (fun _ : ι => 2) => v.1.1) h

theorem w999827 {R : Type} [CommRing R] {f g : MvPolynomial ι ℤ →+* R} (h : ∀ l, f (X l) = g (X l)) :
    f = g :=
  MvPolynomial.ringHom_ext (fun c => RingHom.congr_fun (RingHom.ext_int (f.comp C) (g.comp C)) c) h

theorem w579604 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') :
    w271546 p (fun _ : ι => 2) (w702044 p) ω γ ≤ w271546 p (fun _ : ι => 2) (w702044 p) ω γ' :=
  fun _ hQ => w606670.2 fun a ha => (w606670.1 hQ a ha).trans h

theorem w860551 {ω : ι → ℝ} {γ : ℝ} (h : 0 ≤ γ) : (1 : w090445 p 2 ι) ∈ w271546 p _ (w702044 p) ω γ := by
  classical
  refine w606670.2 fun a ha => ?_
  have ha0 : a = 0 := by
    by_contra h'
    exact (mem_support_iff.1 ha) (by simp [coeff_one, Ne.symm h'])
  subst ha0
  simpa [v957260] using h

theorem w923681 {σ : Type} (S : Finset σ) {ω : ι → ℝ} (f : σ → w090445 p 2 ι) (c : σ → ℝ)
    (h : ∀ s ∈ S, f s ∈ w271546 p _ (w702044 p) ω (c s)) : ∏ s ∈ S, f s ∈ w271546 p _ (w702044 p) ω (∑ s ∈ S, c s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using w860551 (p := p) (ω := ω) le_rfl
  | insert s S hs ih =>
    rw [Finset.prod_insert hs, Finset.sum_insert hs]
    exact w294710 (h s (Finset.mem_insert_self s S)) (ih fun t ht => h t (Finset.mem_insert_of_mem ht))

theorem w295488 (g : MvPolynomial ι ℤ) :
    (symbol p 2 g).coeff 0 = rename w057773 (map (Int.castRingHom (w702044 p)) g) := by
  have h : (WittVector.constantCoeff (p := p) (R := w090445 p 2 ι)).comp
      (eval₂Hom (Int.castRingHom _) (w317477 p (fun _ : ι => 2) (w702044 p))) =
      (rename w057773 : MvPolynomial ι (w702044 p) →ₐ[w702044 p] w090445 p 2 ι).toRingHom.comp (map (Int.castRingHom (w702044 p))) :=
    w999827 fun l => by simp [w317477, w057773, WittVector.constantCoeff_apply]
  have := RingHom.congr_fun h g
  simp only [RingHom.coe_comp, Function.comp_apply, coe_eval₂Hom, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    WittVector.constantCoeff_apply] at this
  exact this

theorem w224449 (g : MvPolynomial ι ℤ) : (symbol p 2 g).coeff 0 ^ p = w899055 p 2 g := by
  have : CharP (w090445 p 2 ι) p := charP_of_injective_algebraMap (MvPolynomial.C_injective _ (w702044 p)) p
  have h : (frobenius (w090445 p 2 ι) p).comp
      ((rename w057773 : MvPolynomial ι (w702044 p) →ₐ[w702044 p] w090445 p 2 ι).toRingHom.comp (map (Int.castRingHom (w702044 p)))) =
      (w199037 p (fun _ : ι => 2) (w702044 p)).toRingHom.comp (map (Int.castRingHom (w702044 p))) :=
    w999827 fun l => by simp [w199037, w317477, w057773, frobenius_def]
  rw [w295488]
  simpa [frobenius_def, w899055] using RingHom.congr_fun h g

theorem w542611 (ω : ι → ℝ) (d : ι →₀ ℕ) :
    v957260 p ω (Finsupp.mapDomain w057773 d) = (d.sum fun l n => (n : ℝ) * ω l) / p := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [v957260, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_smul])]
  simp only [w269440, w057773, Finsupp.sum, Finset.sum_div, nsmul_eq_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  field_simp
  ring

theorem w884755 (ω : ι → ℝ) (g : MvPolynomial ι ℤ) (c : ℝ)
    (h : ∀ d ∈ g.support, (d.sum fun l n => (n : ℝ) * ω l) ≤ c) :
    (symbol p 2 g).coeff 0 ∈ w271546 p _ (w702044 p) ω (c / p) := by
  classical
  rw [w295488]
  refine w606670.2 fun a ha => ?_
  rw [support_rename_of_injective w673523] at ha
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 ha
  rw [w542611]
  exact div_le_div_of_nonneg_right (h d (support_map_subset _ _ hd)) (Nat.cast_nonneg p)

theorem w913817 (g : MvPolynomial ι ℤ) (hg : g.totalDegree ≤ 2) :
    (symbol p 2 g).coeff 0 ∈ w271546 p _ (w702044 p) 1 (2 / p) := by
  refine w884755 1 g 2 fun d hd => ?_
  have h := (le_totalDegree hd).trans hg
  have : ((d.sum fun _ e => e : ℕ) : ℝ) ≤ 2 := by exact_mod_cast h
  simpa [Finsupp.sum] using this

theorem w186269 (w : ι → ℕ) (g : MvPolynomial ι ℤ) (m : ℕ)
    (hg : g.IsWeightedHomogeneous w m) :
    (symbol p 2 g).coeff 0 ∈ w271546 p _ (w702044 p) (fun l => (w l : ℝ)) (m / p) := by
  refine w884755 _ g m fun d hd => le_of_eq ?_
  have h := hg (mem_support_iff.1 hd)
  rw [Finsupp.weight_apply] at h
  rw [← h]
  simp [Finsupp.sum]


section w678714
variable (p) {σ 𝒲 κ : Type} [Fintype σ] (w : ι → ℕ) (g : σ → MvPolynomial ι ℤ) (m : σ → ℕ) (o : 𝒲 → σ → ℝ)
  (D : ℕ) (E : ℝ) (V : 𝒲 → ℝ)

def w943988 (t : ℕ) : Submodule (w702044 p) (w090445 p 2 ι) :=
  ⨆ (a : σ → ℕ) (_ : ∑ s, a s ≤ t * (p * D)) (_ : ∀ v, (t : ℝ) * (V v * p) ≤ ∑ s, a s * o v s),
    Submodule.span (w702044 p) {∏ s, (symbol p 2 (g s)).coeff 0 ^ a s} *
      (w271546 p _ _ 1 (t * D) ⊓ w271546 p _ _ (fun l => (w l : ℝ)) (t * E - (∑ s, a s * m s : ℕ) / p))

def w889142 (ρ : κ → MvPolynomial ι ℤ) (c : ℝ) : Submodule (w702044 p) (w090445 p 2 ι) :=
  w783971 p (w702044 p) 2 D (fun i => symbol p 2 (ρ i)) * w271546 p _ _ 1 c
end w678714

variable {σ 𝒲 κ : Type} [Fintype σ] {w : ι → ℕ} {g : σ → MvPolynomial ι ℤ} {m : σ → ℕ} {o : 𝒲 → σ → ℝ}
  {D : ℕ} {E : ℝ} {V : 𝒲 → ℝ}

theorem w913940 : w280380 p w g m o D E V ≤ w943988 p w g m o D E V 1 := by
  refine iSup_le fun a => iSup_le fun h₁ => iSup_le fun h₂ => ?_
  refine le_iSup_of_le a (le_iSup_of_le (by simpa using h₁) (le_iSup_of_le (fun v => by simpa using h₂ v) ?_))
  simp

theorem w539812 : (1 : w090445 p 2 ι) ∈ w943988 p w g m o D E V 0 := by
  refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem (by simp)
    (Submodule.mem_iSup_of_mem (fun v => by simp) ?_))
  exact Submodule.mem_span_singleton_mul.2
    ⟨1, Submodule.mem_inf.2 ⟨w860551 (by simp), w860551 (by simp)⟩, by simp⟩

theorem w216261 (i j : ℕ) :
    w943988 p w g m o D E V i * w943988 p w g m o D E V j ≤ w943988 p w g m o D E V (i + j) := by
  simp only [w943988, Submodule.iSup_mul, Submodule.mul_iSup, iSup_le_iff]
  intro b hb₁ hb₂ a ha₁ ha₂
  refine Submodule.mul_le.2 fun x hx y hy => ?_
  obtain ⟨q, hq, rfl⟩ := Submodule.mem_span_singleton_mul.1 hx
  obtain ⟨q', hq', rfl⟩ := Submodule.mem_span_singleton_mul.1 hy
  obtain ⟨hq₁, hq₂⟩ := Submodule.mem_inf.1 hq
  obtain ⟨w434895, w271792⟩ := Submodule.mem_inf.1 hq'
  refine Submodule.mem_iSup_of_mem (a + b) (Submodule.mem_iSup_of_mem ?_ (Submodule.mem_iSup_of_mem ?_ ?_))
  · simp only [Pi.add_apply, Finset.sum_add_distrib]
    calc _ ≤ i * (p * D) + j * (p * D) := add_le_add ha₁ hb₁
      _ = (i + j) * (p * D) := by ring
  · intro v
    have h₁ := ha₂ v
    have h₂ := hb₂ v
    simp only [Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    linarith
  · refine Submodule.mem_span_singleton_mul.2 ⟨q * q', Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
    · exact w579604 (le_of_eq (by push_cast; ring)) (w294710 hq₁ w434895)
    · refine w579604 (le_of_eq ?_) (w294710 hq₂ w271792)
      simp only [Pi.add_apply, Nat.cast_sum, Nat.cast_mul, Nat.cast_add, add_mul, Finset.sum_add_distrib]
      ring
    · simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
      ring

theorem w501456 (hg : ∀ s, (g s).totalDegree ≤ 2) (t : ℕ) :
    w943988 p w g m o D E V t ≤ w271546 p _ (w702044 p) 1 (3 * t * D) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine iSup_le fun a => iSup_le fun h₁ => iSup_le fun _ => fun x hx => ?_
  obtain ⟨q, hq, rfl⟩ := Submodule.mem_span_singleton_mul.1 hx
  have hG := w923681 (p := p) Finset.univ (ω := 1) (fun s => (symbol p 2 (g s)).coeff 0 ^ a s)
    (fun s => a s * (2 / p)) fun s _ => w539713 (w913817 (g s) (hg s)) (a s)
  refine w579604 ?_ (w294710 hG (Submodule.mem_inf.1 hq).1)
  have h₁' : (∑ s, (a s : ℝ)) ≤ t * (p * D) := by exact_mod_cast h₁
  rw [← Finset.sum_mul]
  have h₂ : (∑ s, (a s : ℝ)) * (2 / p) ≤ 2 * t * D :=
    calc (∑ s, (a s : ℝ)) * (2 / p) ≤ (t * (p * D)) * (2 / p) := mul_le_mul_of_nonneg_right h₁' (by positivity)
      _ = 2 * t * D := by field_simp
  have h₃ : (0 : ℝ) ≤ t * D := by positivity
  linarith

theorem w038939 {ρ : κ → MvPolynomial ι ℤ} {c d : ℝ} {r q : w090445 p 2 ι} (hr : r ∈ w889142 p D ρ c)
    (hq : q ∈ w271546 p _ (w702044 p) 1 d) : r * q ∈ w889142 p D ρ (c + d) := by
  have : w889142 p D ρ c * w271546 p _ (w702044 p) 1 d ≤ w889142 p D ρ (c + d) := by
    rw [w889142, mul_assoc]
    exact mul_le_mul' le_rfl (Submodule.mul_le.2 fun x hx y hy => w294710 hx hy)
  exact this (Submodule.mul_mem_mul hr hq)

theorem w549948 {ρ : κ → MvPolynomial ι ℤ} {c c' : ℝ} (h : c ≤ c') : w889142 p D ρ c ≤ w889142 p D ρ c' :=
  mul_le_mul' le_rfl (w579604 h)

theorem w572713 {ρ : κ → MvPolynomial ι ℤ} {k : ℕ} (hk : D ≤ k) {c : ℝ} (hc : c ≤ k) :
    w889142 p D ρ c ≤ w712334 p 2 k ρ :=
  mul_le_mul' (Submodule.map_mono (inf_le_inf_left _ (w579604 (by exact_mod_cast hk)))) (w579604 hc)

theorem v027533 (hg : ∀ s, (g s).totalDegree ≤ 2) {ρ : κ → MvPolynomial ι ℤ} {x : w090445 p 2 ι}
    (hx : x ∈ w271546 p _ (w702044 p) 1 D) (hx' : x ∈ w280380 p w g m o D E V ⊔ w712334 p 2 D ρ) (t : ℕ) :
    x ^ t ∈ w943988 p w g m o D E V t ⊔ w889142 p D ρ (3 * t * D) := by
  induction t with
  | zero => exact Submodule.mem_sup_left (by simpa using w539812)
  | succ t ih =>
    obtain ⟨n, hn, r, hr, hnr⟩ := Submodule.mem_sup.1 ih
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hx'
    have hz' : z ∈ w889142 p D ρ D := hz
    have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have h₁ : n * y ∈ w943988 p w g m o D E V (t + 1) := w216261 t 1 (Submodule.mul_mem_mul hn (w913940 hy))
    have h₂ : z * n ∈ w889142 p D ρ (3 * ((t + 1 : ℕ) : ℝ) * D) :=
      w549948 (by push_cast; nlinarith) (w038939 hz' (w501456 hg t hn))
    have h₃ : r * x ∈ w889142 p D ρ (3 * ((t + 1 : ℕ) : ℝ) * D) :=
      w549948 (by push_cast; nlinarith) (w038939 hr hx)
    have e : x ^ (t + 1) = n * y + (z * n + r * x) := by
      rw [pow_succ, ← hnr, ← hyz]
      ring
    rw [e]
    exact add_mem (Submodule.mem_sup_left h₁) (add_mem (Submodule.mem_sup_right h₂) (Submodule.mem_sup_right h₃))

theorem w274763 {g : Fin 6 → MvPolynomial ι ℤ} {m : Fin 6 → ℕ} {o : 𝒲 → Fin 6 → ℝ}
    (ho : ∀ v s, 0 ≤ o v s) (hg : ∀ s, (g s).totalDegree ≤ 2 ∧ (g s).IsWeightedHomogeneous w (m s)) {T k E' : ℕ}
    (hE : T * E ≤ E') (hk : 3 * T * D + 12 ≤ k) {use : Finset (Fin 6 → Fin (T * D + 1))}
    (w379113 : ∀ ψ, (∀ v, T * V v - ∑ s, o v s ≤ ∑ s, (ψ s : ℕ) * o v s) → ψ ∈ use) :
    w943988 p w g m o D E V T ≤ ⨆ ψ ∈ use, Submodule.span (w702044 p) {w899055 p 2 (∏ s, g s ^ (ψ s : ℕ))} *
      (w271546 p _ _ 1 k ⊓ w271546 p _ _ (fun l => (w l : ℝ)) ((E' : ℝ) - (∑ s, (ψ s : ℕ) * m s : ℕ))) := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 hp0
  refine iSup_le fun a => iSup_le fun h₁ => iSup_le fun h₂ => fun x hx => ?_
  obtain ⟨q, hq, rfl⟩ := Submodule.mem_span_singleton_mul.1 hx
  obtain ⟨hq₁, hq₂⟩ := Submodule.mem_inf.1 hq
  have hψ : ∀ s, a s / p < T * D + 1 := fun s => Nat.lt_succ_of_le (Nat.div_le_of_le_mul (by
    calc a s ≤ ∑ s, a s := Finset.single_le_sum (fun s _ => Nat.zero_le (a s)) (Finset.mem_univ s)
      _ ≤ T * (p * D) := h₁
      _ = p * (T * D) := by ring))
  let ψ : Fin 6 → Fin (T * D + 1) := fun s => ⟨a s / p, hψ s⟩
  have w157548 : ∀ s, a s = p * (ψ s : ℕ) + a s % p := fun s => (Nat.div_add_mod (a s) p).symm
  have hr : ∀ s, ((a s % p : ℕ) : ℝ) ≤ p := fun s => by exact_mod_cast (Nat.mod_lt _ hp0).le
  have hmem : ψ ∈ use := w379113 ψ fun v => by
    have hle : ∑ s, (a s : ℝ) * o v s ≤ p * (∑ s, ((ψ s : ℕ) : ℝ) * o v s + ∑ s, o v s) := by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun s _ => ?_
      have ha : (a s : ℝ) = p * ((ψ s : ℕ) : ℝ) + ((a s % p : ℕ) : ℝ) := by exact_mod_cast w157548 s
      have := mul_le_mul_of_nonneg_right (hr s) (ho v s)
      rw [ha, add_mul]
      linarith
    have h₃ : (p : ℝ) * (T * V v) ≤ p * (∑ s, ((ψ s : ℕ) : ℝ) * o v s + ∑ s, o v s) :=
      calc (p : ℝ) * (T * V v) = T * (V v * p) := by ring
        _ ≤ _ := h₂ v
        _ ≤ _ := hle
    have h₄ := le_of_mul_le_mul_left h₃ hp
    linarith
  refine Submodule.mem_iSup_of_mem ψ (Submodule.mem_iSup_of_mem hmem ?_)
  refine Submodule.mem_span_singleton_mul.2
    ⟨(∏ s, (symbol p 2 (g s)).coeff 0 ^ (a s % p)) * q, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine w579604 ?_ (w294710 (w923681 Finset.univ _ (fun s => ((a s % p : ℕ) : ℝ) * (2 / p))
      fun s _ => w539713 (w913817 (g s) (hg s).1) _) hq₁)
    have w367731 : ∀ s, ((a s % p : ℕ) : ℝ) * (2 / p) ≤ 2 := fun s =>
      calc ((a s % p : ℕ) : ℝ) * (2 / p) ≤ p * (2 / p) := mul_le_mul_of_nonneg_right (hr s) (by positivity)
        _ = 2 := by field_simp
    have hsum : ∑ s : Fin 6, ((a s % p : ℕ) : ℝ) * (2 / p) ≤ 12 :=
      calc _ ≤ ∑ _s : Fin 6, (2 : ℝ) := Finset.sum_le_sum fun s _ => w367731 s
        _ = 12 := by norm_num
    have hk' : (3 * T * D + 12 : ℝ) ≤ k := by exact_mod_cast hk
    have w039027 : (0 : ℝ) ≤ T * D := by positivity
    linarith
  · refine w579604 ?_ (w294710 (w923681 Finset.univ _ (fun s => ((a s % p : ℕ) : ℝ) * (m s / p))
      fun s _ => w539713 (w186269 w (g s) (m s) (hg s).2) _) hq₂)
    have hsplit : ((∑ s, a s * m s : ℕ) : ℝ) =
        p * ((∑ s, (ψ s : ℕ) * m s : ℕ) : ℝ) + ∑ s, ((a s % p : ℕ) : ℝ) * m s := by
      have : ∑ s, a s * m s = p * ∑ s, (ψ s : ℕ) * m s + ∑ s, (a s % p) * m s := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        conv_lhs => rw [w157548 s]
        ring
      rw [this]
      push_cast
      ring
    have w055441 : ∑ s, ((a s % p : ℕ) : ℝ) * (m s / p) = (∑ s, ((a s % p : ℕ) : ℝ) * m s) / p := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [hsplit, w055441]
    have key : (∑ s, ((a s % p : ℕ) : ℝ) * m s) / p + (T * E - (p * ((∑ s, (ψ s : ℕ) * m s : ℕ) : ℝ) +
        ∑ s, ((a s % p : ℕ) : ℝ) * m s) / p) = T * E - ((∑ s, (ψ s : ℕ) * m s : ℕ) : ℝ) := by
      field_simp
      ring
    linarith
  · have w462571 : ∀ s, (symbol p 2 (g s)).coeff 0 ^ a s =
        w899055 p 2 (g s) ^ (ψ s : ℕ) * (symbol p 2 (g s)).coeff 0 ^ (a s % p) := fun s => by
      rw [← w224449, ← pow_mul, ← pow_add, ← w157548 s]
    have hb : w899055 p 2 (∏ s, g s ^ (ψ s : ℕ)) = ∏ s, w899055 p 2 (g s) ^ (ψ s : ℕ) := by
      simp only [w899055, map_prod, map_pow]
    rw [hb, Finset.prod_congr rfl fun s _ => w462571 s, Finset.prod_mul_distrib]
    ring

end w466060

open w466060 in
theorem w219687 : w466060 := by
  intro p _ ι κ 𝒲 w ρ g m o D T k E' E V Λ P use ho hg hΛ hmem hE hk w379113
  have hx := v027533 (fun s => (hg s).1) hΛ hmem T
  have w462571 : w899055 p 2 (Λ ^ T) * P ^ T = (w899055 p 2 Λ * P) ^ T := by
    rw [mul_pow]
    simp only [w899055, map_pow]
  unfold w011663
  rw [w462571]
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · rw [pow_zero]
    exact Submodule.mem_sup_left (w274763 ho hg hE hk w379113 w539812)
  · have w732115 : D ≤ k := by nlinarith
    have hc : (3 * (T : ℝ) *    D) ≤ k := by exact_mod_cast (by omega : 3 * T * D ≤ k)
    exact sup_le_sup (w274763   ho hg hE hk w379113) (w572713 w732115 hc) hx

end w439130.Flat.v033979
