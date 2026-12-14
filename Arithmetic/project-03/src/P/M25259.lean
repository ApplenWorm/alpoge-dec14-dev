module
public import P.M90814
public import P.M57791
public import P.M87933

@[expose] public section

noncomputable section

open w357961 w563048.V w655421 Polynomial IntermediateField Module w439130.w250134.w274735
open scoped WithZero Polynomial.Bivariate

namespace w439130.w250134

variable {s : w119141} {ψ φ A : Type} [CommRing A] {t : w577912 s ψ φ A} {c : w695717 s ψ φ}

theorem w577912.w776169.w710726 (h : t.w776169 c) (hT : w177396) (p : ℕ) [Fact p.Prime] (f : φ)
    {i j : Fin s.β.r} (hij : i ≠ j) :
    (fun x : w281707 p A => (v545052 p (t.small c f) ^ p) x *
      v370472.w285178 p (x (t.base.v080867 j) - x (t.base.v080867 i))) ∈ w714333 p (t.v135461 c (.inr f)) (2 * p) := by
  have w990265 : (fun x : w281707 p A => (v545052 p (t.small c f) ^ p) x *
      v370472.w285178 p (x (t.base.v080867 j) - x (t.base.v080867 i))) =
      ((c.lower f i j : w080701.w702044 p) - c.raise f i j) • w476218 p (t.small c f) +
        v545052 p (t.w633405 f i j) ^ p * w476218 p (t.part f i j) := by
    funext x
    have hu : (x (t.small c f)).coeff 0 ≠ 0 := by
      intro h0
      have h1 := congrArg (fun w => w.coeff 0) (congrArg x (h.w411294 f))
      simp [map_mul, WittVector.mul_coeff_zero, h0] at h1
    have key := hT.w153880 p (w080701.w702044 p) (x (t.small c f)) (x (t.part f i j)) (x (t.w633405 f i j))
      (x (t.base.v080867 j) - x (t.base.v080867 i)) (c.raise f i j) (c.lower f i j) hu
      (by rw [← map_sub, ← map_pow, ← map_mul, ← map_pow, ← map_mul, h.part f i j hij])
      (by rw [← map_mul, h.w633405 f i j hij])
    simp only [Pi.pow_apply, w395258, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, w476218, smul_eq_mul]
    rw [key]
  rw [w990265]
  have hs : t.small c f ∈ t.v135461 c (.inr f) := Set.mem_insert _ _
  have hp : t.part f i j ∈ t.v135461 c (.inr f) := Set.mem_insert_of_mem _ (Or.inl (Or.inr ⟨(i, j), rfl⟩))
  have hc : t.w633405 f i j ∈ t.v135461 c (.inr f) := Set.mem_insert_of_mem _ (Or.inr ⟨(i, j), rfl⟩)
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ (w251555 subset_rfl (by omega) (w076632 hs))) ?_
  exact w251555 subset_rfl (by omega)
    (w346921 (w115614 (w952718 hc) p) (w076632 hp))

private theorem w231214 {p : ℕ} [Fact p.Prime] {Z Z' : Set A} (w512847 : Z ⊆ Z') {n : ℕ}
    {G : (w499213 p A)[X]} (hG : G ∈ v370472.w331577 (w087422 p Z) n) : G ∈ v370472.w331577 (w087422 p Z') n := by
  intro l
  exact ⟨fun hl => w251555 w512847 le_rfl ((hG l).1 hl), (hG l).2⟩

private theorem w515303 {ι M : Type} [Fintype ι] [DecidableEq ι] [CommMonoid M] (F : ι → M) (a b : ι)
    (m : ℕ) : ∏ l, F l ^ (Pi.single a m + Pi.single b 1 : ι → ℕ) l = F a ^ m * F b := by
  simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  rw [Finset.prod_eq_single a (fun l _ hl => by rw [Pi.single_eq_of_ne hl, pow_zero]) (by simp),
    Finset.prod_eq_single b (fun l _ hl => by rw [Pi.single_eq_of_ne hl, pow_zero]) (by simp)]
  simp

private theorem v719382 {ι : Type} [Fintype ι] [DecidableEq ι] (a b : ι) (m : ℕ) :
    ∑ l, (Pi.single a m + Pi.single b 1 : ι → ℕ) l = m + 1 := by
  simp [Finset.sum_add_distrib]
theorem w577912.w776169.w333738 [Finite φ] (h : t.w776169 c) (hT : w177396) :
    ∃ k : ℕ, ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (f : φ) (i j : w962455 s.σ.g) (m : ℕ),
      i.1.1 * m + j.1.1 = p + 1 → ∀ C : ∀ x : w281707 p A, w574486 t.base x,
        v545052 p (t.small c f) ^ p *
          v545052 p (t.classes.scale f (.inl i) ^ m * t.classes.scale f (.inl j)) *
          (fun x => (C x).w309539 i j m) ∈ w714333 p (t.v135461 c (.inr f)) (k * p) := by
  classical
  obtain ⟨D, hD⟩ := w950109.w776169.w249632 h.base h.classes
  refine ⟨s.σ.w095456 * s.β.d + 20 * Fintype.card (Fin s.β.r) ^ 2 + 3 + 4 * D + 1,
    fun p _ hkp f i j m hm C => ?_⟩
  have hp : s.σ.w095456 * s.β.d < p := by omega
  have w506359 : 4 ≤ i.1.1 := (Finset.mem_Icc.1 i.1.2).1
  have hmp : m ≤ p + 1 := by nlinarith
  have hs : t.small c f ∈ t.v135461 c (.inr f) := Set.mem_insert _ _
  have w005232 : t.classes.v135461 c.tow405116 t.base f ⊆ t.v135461 c (.inr f) := fun z hz =>
    Set.mem_insert_of_mem _ (Or.inl (Or.inl (Or.inl hz)))
  choose res hres w423081 using fun x => w185055 (k := w080701.w702044 p)
    (w574486.w183766 (C x) h.base)
  set sc : w281707 p A → w852238 s.σ.g → w080701.w702044 p := fun x => (t.classes.w560990 x.v711957).scale f
  have hinj : ∀ x : w281707 p A, Function.Injective fun l => (x (t.base.v080867 l)).coeff 0 := fun x =>
    ((h.base.map x.v711957).w409720 (C x).w482450).injective
  have w502249 : ∀ q ∈ c.w123202 f,
      (fun x : w281707 p A => v370472.w252216 (fun l => (x (t.base.v080867 l)).coeff 0) q) ∈
        (w087422 p (t.v135461 c (.inr f))).level 1 := by
    intro q hq
    have he : (fun x : w281707 p A => v370472.w252216 (fun l => (x (t.base.v080867 l)).coeff 0) q) =
        v545052 p (t.base.v455516 q) := by
      funext x
      have e := w201712.w427319 (h.base.map x.v711957).branch (c.ne_of_mem f q hq)
      rw [w201712.w552609] at e
      exact e.symm
    rw [he]
    exact w952718 (Set.mem_insert_of_mem _ (Or.inl (Or.inl (Or.inr ⟨q, hq, rfl⟩))))
  have w108786 : v545052 p (t.small c f) ^ p ∈ (w087422 p (t.v135461 c (.inr f))).level p := by
    have w462571 := w115614 (w952718 (p := p) hs) p
    rw [mul_one] at w462571
    exact w462571
  have w003287 : ∀ (T : Finset (Fin s.β.r)) (i' j' : Fin s.β.r), v370472.w289150 (c.w123202 f) T i' j' →
      ∃ G ∈ v370472.w331577 (w087422 p (t.v135461 c (.inr f))) (D * (m + 2)), ∀ x : w281707 p A,
        (C x).w945758 (sc x (.inl i) ^ m * sc x (.inl j)) i j m *
            algebraMap (w080701.w702044 p) (w080701.w702044 p)⟮(C x).v854560⟯
              ((x (t.base.v080867 j')).coeff 0 - (x (t.base.v080867 i')).coeff 0) ^ (p + 1) *
            aeval ((AdjoinSimple.gen (w080701.w702044 p) (C x).v854560 -
                algebraMap (w080701.w702044 p) (w080701.w702044 p)⟮(C x).v854560⟯ ((x (t.base.v080867 i')).coeff 0)) /
                algebraMap (w080701.w702044 p) (w080701.w702044 p)⟮(C x).v854560⟯
                  ((x (t.base.v080867 j')).coeff 0 - (x (t.base.v080867 i')).coeff 0))
              (v370472.w617463 (v370472.w252216 fun l => (x (t.base.v080867 l)).coeff 0) T i' j') ^ (p + 1) =
          aeval ((AdjoinSimple.gen (w080701.w702044 p) (C x).v854560 -
                algebraMap (w080701.w702044 p) (w080701.w702044 p)⟮(C x).v854560⟯ ((x (t.base.v080867 i')).coeff 0)) /
                algebraMap (w080701.w702044 p) (w080701.w702044 p)⟮(C x).v854560⟯
                  ((x (t.base.v080867 j')).coeff 0 - (x (t.base.v080867 i')).coeff 0))
            (G.map (Pi.evalRingHom (fun _ => w080701.w702044 p) x)) := by
    intro T i' j' hc
    let v : v189202 (Fin s.β.r) := ⟨(T, i', j'), hc.1, hc.2.1, hc.2.2.1⟩
    obtain ⟨Q, hQ, w931161⟩ := hD p f (.inr v) (c.w883469 f v hc) (Pi.single (.inl i) m + Pi.single (.inl j) 1)
    rw [v719382] at hQ
    refine ⟨Q, w231214 w005232 hQ, fun x => ?_⟩
    have hQx := w931161 x (C x).w482450
    rw [w515303] at hQx
    exact (C x).w425740 h.base (sc x) hm v hQx rfl rfl
  have key := hT.w589153 p (w080701.w702044 p) (Fin s.β.r) (w281707 p A) (w087422 p (t.v135461 c (.inr f)))
    (fun l x => x (t.base.v080867 l)) (fun x => (w080701.w702044 p)⟮(C x).v854560⟯)
    (fun x => AdjoinSimple.gen (w080701.w702044 p) (C x).v854560)
    (fun x => (C x).w945758 (sc x (.inl i) ^ m * sc x (.inl j)) i j m) res
    (v545052 p (t.small c f) ^ p) (c.w123202 f) (D * (m + 2)) hinj hres w502249 w108786
    (fun i' j' hij => h.w710726 hT p f hij) w003287 Finset.univ c.root (c.w050328 f)
  have heq : v545052 p (t.small c f) ^ p *
      v545052 p (t.classes.scale f (.inl i) ^ m * t.classes.scale f (.inl j)) *
        (fun x => (C x).w309539 i j m) = fun x => (v545052 p (t.small c f) ^ p) x *
          ∑ l ∈ Finset.univ, res x ((x (t.base.v080867 l)).coeff 0)
            ((C x).w945758 (sc x (.inl i) ^ m * sc x (.inl j)) i j m *
              aeval (AdjoinSimple.gen (w080701.w702044 p) (C x).v854560)
                (v370472.w199371 p (x (t.base.v080867 l)) - v370472.w199371 p (x (t.base.v080867 c.root)))) := by
    funext x
    rw [Pi.mul_apply, Pi.mul_apply, mul_assoc]
    congr 1
    have hu : v545052 p (t.classes.scale f (.inl i) ^ m * t.classes.scale f (.inl j)) x =
        sc x (.inl i) ^ m * sc x (.inl j) := by
      change x.v711957 _ = _
      rw [map_mul, map_pow]
      rfl
    rw [hu]
    exact (C x).w685385 h.base hp (w423081 x) _ hm c.root
  rw [heq]
  refine w251555 subset_rfl ?_ key
  have h1 : D * (m + 2) ≤ 4 * D * p := by
    have w304552 : m + 2 ≤ 4 * p := by omega
    calc D * (m + 2) ≤ D * (4 * p) := Nat.mul_le_mul_left D w304552
      _ = 4 * D * p := by ring
  have h2 : (20 * Fintype.card (Fin s.β.r) ^ 2 + 3) * p + 4 * D * p ≤
      (s.σ.w095456 * s.β.d + 20 * Fintype.card (Fin s.β.r) ^ 2 + 3 + 4 * D + 1) * p := by
    rw [← add_mul]
    exact Nat.mul_le_mul_right p (by omega)
  omega

theorem w577912.w776169.w095528 [Finite φ] (h : t.w776169 c) (hT : w177396) :
    ∃ k : ℕ, ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (f : φ) (j : w962455 s.σ.g) (m : ℕ),
      4 * (8 * s.σ.g - 8) < j.1.1 → 4 * (8 * s.σ.g - 8) * m + j.1.1 = p + 1 →
      ∀ C : ∀ x : w281707 p A, w574486 t.base x, ∃ r ∈ w714333 p (t.v135461 c (.inr f)) (k * p),
        (fun x => (C x).w309539 c.w296523 j m) = v545052 p (t.v490912 c (.inr f)) ^ p * r := by
  classical
  obtain ⟨k₀, hk₀⟩ := h.w333738 hT
  refine ⟨k₀ + 16 * (8 * s.σ.g - 8) + c.A + 3, fun p _ hkp f j m hj hm C => ?_⟩
  have w061180 : j.1.1 ≤ 8 * (8 * s.σ.g - 8) + 2 := (Finset.mem_Icc.1 j.1.2).2
  have hS := hk₀ p (by omega) f c.w296523 j m hm C
  rw [h.w191871 f, h.w505449 f j hj] at hS
  set N := (8 * s.σ.g - 8) * m with hN
  have hm' : 4 * N + j.1.1 = p + 1 := by rw [hN, ← mul_assoc]; exact hm
  set e := c.ε f
  set r' := 8 * N - c.A - p
  have hsum : 8 * N = p + r' + c.A := by omega
  have w751579 : t.base.w389306 ^ e ∈ t.v135461 c (.inr f) :=
    Set.mem_insert_of_mem _ (Or.inl (Or.inl (Or.inl (Set.mem_insert _ _))))
  refine ⟨v545052 p (t.base.w389306 ^ e) ^ r' * (v545052 p (t.small c f) ^ p *
    v545052 p ((t.base.q ^ (8 * (8 * s.σ.g - 8) * e)) ^ m * t.base.w389306 ^ (c.A * e)) *
      fun x => (C x).w309539 c.w296523 j m), ?_, ?_⟩
  · have h1 := w346921 (w115614 (w952718 (p := p) w751579) r') hS
    refine w251555 subset_rfl ?_ h1
    have w347094 : r' ≤ 3 * p := by omega
    nlinarith
  · have hu : v545052 p (t.small c f) * v545052 p (t.w363970 c f) = 1 := by
      rw [← map_mul, h.w411294, map_one]
    have hq : v545052 p t.base.q * v545052 p t.base.w389306 = 1 := by
      rw [← map_mul, h.base.w673934, map_one]
    have w354342 : 8 * (8 * s.σ.g - 8) * e * m = e * (p + r' + c.A) := by rw [← hsum, hN]; ring
    simp only [w577912.v490912, map_mul, map_pow, ← pow_mul, w354342]
    calc (fun x => (C x).w309539 c.w296523 j m) =
        (v545052 p (t.small c f) * v545052 p (t.w363970 c f)) ^ p *
          (v545052 p t.base.q * v545052 p t.base.w389306) ^ (e * (p + r' + c.A)) *
            fun x => (C x).w309539 c.w296523 j m := by rw [hu, hq, one_pow, one_pow, one_mul, one_mul]
      _ = _ := by ring

end w439130.w250134
