import P.M52151

namespace w595962.v274497

open w242173.K w123946 Matrix w807688 NumberField Height Module w544855 v240081 w439130.w611278.v274497

namespace w300461

variable {g k G : ℕ} {Γ : Subgroup (RingAut ℂ)}

def w367761 {g k : ℕ} (X : w544855 g k Γ) (σ : Γ) : AddSubgroup (V (Fin g) × V (Fin g)) :=
  AddSubgroup.ofSub {q | X.w581457 σ q.1 q.2}
    (let ⟨a', h⟩ := w086093 w401481 g k Γ X σ 0; ⟨(0, a'), h⟩)
    fun x hx y hy => by
      change X.w581457 σ (x + -y).1 (x + -y).2
      simp only [← sub_eq_add_neg]
      exact w740172 w401481 (w086093 w401481) (w951998 w401481) g k Γ X σ _ _ _ _ hx hy

theorem w165514 {X : w544855 g k Γ} {σ : Γ} {q : V (Fin g) × V (Fin g)} :
    q ∈ w367761 X σ ↔ X.w581457 σ q.1 q.2 :=
  Iff.rfl

theorem v499198 (X : w544855 g k Γ) (a : w811617 (Fin g)) :
    ∃ m : ℕ, m ≠ 0 ∧ m • (a : w811617 (Fin g) ⧸ X.lattice) = 0 := by
  obtain ⟨m, m₀, hm⟩ := w663529.w876982 a
  refine ⟨k * m, mul_ne_zero X.ne_zero m₀, ?_⟩
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, mul_smul]
  exact X.exponent _ hm

variable {X : w544855 g k Γ} {W : w544855 G 1 Γ} {ψ : Fin 8 → Hom X W} {χ : Hom W X} {i₀ : Fin 8}

theorem w460501 (χ : Hom W X) {x : V (Fin G)} (h : x ∈ W.v610481) : χ.real x ∈ X.v610481 := by
  obtain ⟨a, ha, rfl⟩ := (w544855.w030019 (X := W)).1 h
  exact (w544855.w030019 (X := X)).2 ⟨χ.w129731 a, χ.lattice a ha, (χ.w871221 a).symm⟩

theorem w813175 (σ : Γ) (a : Fin 8 → w811617 (Fin g))
    (h : ∀ i, X.action σ (a i : w811617 (Fin g) ⧸ X.lattice) = a i) :
    W.action σ ((∑ i, (ψ i).w129731 (a i) : w811617 (Fin G)) : w811617 (Fin G) ⧸ W.lattice) =
      (∑ i, (ψ i).w129731 (a i) : w811617 (Fin G)) := by
  rw [QuotientAddGroup.mk_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => (ψ i).action σ _ _ (h i)


theorem w587584 (hs : w499469 ψ χ i₀) (σ : Γ) {b b' : V (Fin G)} (h : W.w581457 σ b b') :
    X.w581457 σ (χ.real b) (χ.real b') := by
  obtain ⟨d, -, hd⟩ := hs.scalar
  obtain ⟨a, rfl⟩ := hs.real b
  choose a' ha' using fun i => w086093 w401481 _ _ _ X σ (a i)
  have un := w951998 w401481
  have hW : W.w581457 σ (∑ i, (ψ i).real (a i)) (∑ i, (ψ i).real (a' i)) := by
    have := w165514.1 (sum_mem fun i _ =>
      w165514.2 (w656138.w913894 (hs.embedding i) (ha' i)) :
        ∑ i, ((ψ i).real (a i), (ψ i).real (a' i)) ∈ w367761 W σ)
    simpa [Prod.fst_sum, Prod.snd_sum] using this
  have hX : X.w581457 σ (∑ i, d i • a i) (∑ i, d i • a' i) := by
    have := w165514.1 (sum_mem fun i _ => zsmul_mem (w165514.2 (ha' i)) (d i) :
        ∑ i, d i • (a i, a' i) ∈ w367761 X σ)
    simpa [Prod.fst_sum, Prod.snd_sum] using this
  have e : ∀ c : Fin 8 → V (Fin g), χ.real (∑ i, (ψ i).real (c i)) = ∑ i, d i • c i := fun c => by
    simp [map_sum, hd]
  have hp := w460501 χ (((un _ _ _ W σ).1 _ _ _ _ hW (by rw [sub_self]; exact zero_mem _)).1 h)
  rw [map_sub, e] at hp
  rw [e]
  exact ((un _ _ _ X σ).1 _ _ _ _ hX (by rw [sub_self]; exact zero_mem _)).2 hp

theorem w727498 (hs : w499469 ψ χ i₀) {e : w340002 →+* ℂ} (h : w840561 X e) : w840561 W e := by
  intro n n₀
  let v : Bool × Fin G → w811617 (Fin G) := fun t =>
    if t.1 then (Pi.single t.2 (n : ℚ)⁻¹, 0) else (0, Pi.single t.2 (n : ℚ)⁻¹)
  choose a ha using fun t => hs.w129731 (v t)
  choose m m₀ hm using fun q : (Bool × Fin G) × Fin 8 => v499198 X (a q.1 q.2)
  obtain ⟨Z, w512847⟩ := h (∏ q, m q) (Finset.prod_ne_zero_iff.2 fun q _ => m₀ q)
  refine ⟨Z, fun σ hσ y hy => ?_⟩
  have fix : ∀ t, W.action σ (v t : w811617 (Fin G) ⧸ W.lattice) = v t := fun t => by
    rw [ha t]
    refine w813175 σ _ fun i => w512847 σ hσ _ ?_
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ (t, i))
    rw [hc, mul_comm, mul_smul, hm, smul_zero]
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨l, hl⟩ := w663529.w230604.1
    (W.le ((QuotientAddGroup.eq_zero_iff _).1 (by rw [QuotientAddGroup.mk_nsmul]; exact hy)))
  have n₁ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 n₀
  have hc : c = ∑ t, (if t.1 then l.1 t.2 else l.2 t.2) • v t := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · have := congrFun (congrArg Prod.fst hl) i
      rw [Prod.smul_fst, Pi.smul_apply, nsmul_eq_mul] at this
      dsimp only at this
      simp [v, Fintype.sum_prod_type, Finset.sum_apply, Prod.fst_sum, Pi.single_apply, ← this]
      field_simp
    · have := congrFun (congrArg Prod.snd hl) i
      rw [Prod.smul_snd, Pi.smul_apply, nsmul_eq_mul] at this
      dsimp only at this
      simp [v, Fintype.sum_prod_type, Finset.sum_apply, Prod.snd_sum, Pi.single_apply, ← this]
      field_simp
  rw [hc, QuotientAddGroup.mk_sum, map_sum]
  simp only [QuotientAddGroup.mk_zsmul, map_zsmul, fix]

theorem w352677 (hs : w499469 ψ χ i₀) {σ : Γ} {p : ℕ} (hp : p.Prime) (h : X.w644599 σ p) :
    W.w644599 σ p := by
  intro n y hn hy
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨a, rfl⟩ := hs.w129731 c
  choose m m₀ hm using fun i => v499198 X (a i)
  set M := ∏ i, m i
  have hM : ∀ i, M • (a i : w811617 (Fin g) ⧸ X.lattice) = 0 := fun i => by
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
    rw [show M = m i * c from hc, mul_comm, mul_smul, hm, smul_zero]
  have M₀ : M ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => m₀ i
  have n₀ : n ≠ 0 := by rintro rfl; exact hn (dvd_zero p)
  set u := (p ^ M.factorization p) ^ n.totient
  have hu : u • ((∑ i, (ψ i).w129731 (a i) : w811617 (Fin G)) : w811617 (Fin G) ⧸ W.lattice) =
      (∑ i, (ψ i).w129731 (a i) : w811617 (Fin G)) :=
    (nsmul_eq_nsmul_iff_modEq.2 ((Nat.ModEq.pow_totient (Nat.Coprime.pow_left _
      ((Nat.Prime.coprime_iff_not_dvd hp).2 hn))).of_dvd (addOrderOf_dvd_of_nsmul_eq_zero hy))).trans (one_nsmul _)
  have fix : ∀ i, X.action σ ((u • a i : w811617 (Fin g)) : w811617 (Fin g) ⧸ X.lattice) = (u • a i : w811617 (Fin g)) := by
    intro i
    refine h (M / p ^ M.factorization p) _ ((Nat.Prime.coprime_iff_not_dvd hp).1 (Nat.coprime_ordCompl hp M₀)) ?_
    obtain ⟨r, hr⟩ : p ^ M.factorization p ∣ u := dvd_pow_self _ (Nat.totient_pos.2 (Nat.pos_of_ne_zero n₀)).ne'
    have hu' : M / p ^ M.factorization p * u = r * M := by
      calc M / p ^ M.factorization p * u = r * (p ^ M.factorization p * (M / p ^ M.factorization p)) := by
            rw [hr]; ring
        _ = r * M := by rw [Nat.ordProj_mul_ordCompl_eq_self]
    rw [QuotientAddGroup.mk_nsmul, ← mul_smul, hu', mul_smul, hM, smul_zero]
  have e : (u • ∑ i, (ψ i).w129731 (a i) : w811617 (Fin G)) = ∑ i, (ψ i).w129731 (u • a i) := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => (map_nsmul _ _ _).symm
  rw [← hu, ← QuotientAddGroup.mk_nsmul, e, w813175 σ _ fix]

end w300461

theorem w460858 : w300461 := fun _ _ _ _ _ _ _ _ _ hs =>
  ⟨fun _ => w300461.w727498 hs, fun _ =>
    ⟨fun _ _ => w300461.w587584 hs _, fun _ hp => w300461.w352677 hs hp⟩⟩

end w595962.v274497
