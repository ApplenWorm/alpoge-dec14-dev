module
public import P.M51047
public import P.M91920
public import P.M77159

@[expose] public section

noncomputable section

namespace w439130.w611278.w960669.w125629

open MvPolynomial w439130.w611278 w439130.w056416 w439130.v587466 Matrix Complex

variable {g M : ℕ}

theorem w205922 (T : w651927 g M) {N : ℕ} (hN : 0 < N) (hc : T.c ∣ N) (o : Fin T.r) :
    (T.c : w660187 g)⁻¹ ∈ v108557 (w660187 g) (T.v796865 N o) := by
  obtain ⟨q, hq⟩ := hc
  have w190203 : (q : w660187 g) ≠ 0 := Nat.cast_ne_zero.2 fun h => by simp [h] at hq; omega
  have w982931 : (T.c : w660187 g) ≠ 0 := Nat.cast_ne_zero.2 T.w444814.ne'
  have hch := T.w154615 o
  have e : (T.c : w660187 g)⁻¹ = (q : w660187 g) *
      algebraMap T.cone.w708171 (w660187 g) (T.cone.w353766 (T.ch o)) *
        (algebraMap T.cone.w708171 (w660187 g) (T.v796865 N o))⁻¹ := by
    rw [T.w710961, hq]
    push_cast
    field_simp
  rw [e]
  exact mul_mem (mul_mem (Subalgebra.natCast_mem _ q) (Subalgebra.algebraMap_mem _ _))
    (Algebra.subset_adjoin (Set.mem_singleton _))

theorem w766233 (T : w651927 g M) {N : ℕ} (hN : 0 < N) (hc : T.c ∣ N) (o : Fin T.r)
    (f : Frame g M) :
    w837711 g (w725268 M f) ∈ (algebraMap (T.w613535 N o) (w660187 g)).range := by
  have w982931 : (T.c : w660187 g) ≠ 0 := Nat.cast_ne_zero.2 T.w444814.ne'
  refine ⟨⟨(T.c : w660187 g)⁻¹, w205922 T hN hc o⟩ *
    algebraMap T.cone.w708171 (T.w613535 N o) (T.cone.w353766 (T.cone.W (T.w322887.symm f))), ?_⟩
  rw [map_mul, T.w189062]
  show (T.c : w660187 g)⁻¹ * algebraMap T.cone.w708171 (w660187 g) (T.cone.w353766 (T.cone.W (T.w322887.symm f))) = _
  rw [T.w968783, T.w426594, Equiv.apply_symm_apply, w436613, ← mul_assoc,
    inv_mul_cancel₀ w982931, one_mul]

theorem w234430 (T : w651927 g M) (a : T.cone.θ) :
    algebraMap T.cone.w708171 (w660187 g) (T.cone.w353766 (X (.inl a))) = w837711 g (w252331 M (T.w693887 a)) := by
  simpa using w808686.w651927.w297230 T (T.w693887 a)

theorem w166610 (T : w651927 g M) (φ : T.cone.Φ) :
    algebraMap T.cone.w708171 (w660187 g) (T.cone.w353766 (T.cone.W φ)) =
      T.c * w837711 g (w725268 M (T.w322887 φ)) := by
  rw [T.w968783, T.w426594, w436613]

theorem w895844 {ι : Type} [Fintype ι] (f : Frame g M) (i : w594081 g) (w : ι → w594081 g → w660187 g) :
    w635428 f i (∑ c, w c) = ∑ c, w635428 f i (w c) := by
  simp only [w504253, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

theorem w841008 (T : w651927 g M) (R : w935068 g M → w246527 g M →
    w246527 g M → w935068 g M → MvPolynomial (Option (w935068 g M)) ℤ)
    (U : T.cone.A → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) (a : T.cone.θ) (e e' : w246527 g M)
    (c : T.cone.θ) :
    algebraMap T.cone.w708171 (w660187 g) (Ideal.Quotient.mk T.cone.I ((w209312 T R U).R a e e' c)) =
      aeval (fun o : Option (w935068 g M) => o.elim (algebraMap ℂ (w660187 g) (w794249 M))
        fun b => w837711 g (w252331 M b)) (R (T.w693887 a) e e' (T.w693887 c)) := by
  show ((algebraMap T.cone.w708171 (w660187 g)).comp (Ideal.Quotient.mk T.cone.I)) (aeval _ _) = _
  erw [w418931]
  congr 2
  funext o
  cases o with
  | none =>
    show algebraMap T.cone.w708171 (w660187 g) (T.cone.w353766 T.root) = _
    rw [T.w643107, T.w898745, w335943]
    rfl
  | some b =>
    show algebraMap T.cone.w708171 (w660187 g) (T.cone.w353766 (X (.inl (T.w693887.symm b)))) = _
    rw [w234430, Equiv.apply_symm_apply]
    rfl

theorem w032810 (T : w651927 g M) (hM : 0 < M) (h2 : 2 ∣ M) {N : ℕ} (hN : 0 < N) (hN2 : 2 * T.N₀ ∣ N)
    (hc : T.c ∣ N) {s : ℕ} {R : w935068 g M → w246527 g M → w246527 g M →
      w935068 g M → MvPolynomial (Option (w935068 g M)) ℤ} (hR : w631448 s R)
    (U : T.cone.A → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) (c₀ : w935068 g M) (φ : T.cone.Φ)
    (i : w594081 g) :
    ∃ (v : Matrix (Fin g) (Fin g) (w660187 g)) (d : w935068 g M → Derivation ℤ (w660187 g) (w660187 g)),
      (∀ c j, d c (algebraMap T.cone.w708171 (w660187 g) (T.cone.w353766 (X (.inl (T.w693887.symm (T.w322887 φ j)))))) =
        if i = j then algebraMap T.cone.w708171 (w660187 g) (T.cone.w353766 (T.cone.W φ)) else 0) ∧
      (∀ o c a, d c (w907575 M a / w907575 M c) ∈
        w667821 (v108557 (w660187 g) (T.v796865 N o)) (w907575 M) c) ∧
      (∀ c z, d c z = d c₀ z - ∑ j, ∑ l, v j l *
        (w895158 l (w907575 M c / w907575 M c₀) /
          (w907575 M c / w907575 M c₀) * w895158 j z)) ∧
      (∀ o (e e' : w935068 g M), w024281 M e ⬝ᵥ v *ᵥ w024281 M e' ∈
        v108557 (w660187 g) (T.v796865 N o)) ∧
      ∀ a (e e' : w246527 g M), 2 ^ g * algebraMap T.cone.w708171 (w660187 g)
          (Ideal.Quotient.mk T.cone.I (X (.inl a))) ^ 2 * (w024281 M e.1 ⬝ᵥ v *ᵥ w024281 M e'.1) =
        ∑ c, algebraMap T.cone.w708171 (w660187 g) (Ideal.Quotient.mk T.cone.I ((w209312 T R U).R a e e' c)) *
          d c₀ (algebraMap T.cone.w708171 (w660187 g) (Ideal.Quotient.mk T.cone.I (X (.inl c)))) := by
  set f := T.w322887 φ
  have B := fun o => (T.w993717 (M := M) hN hN2 o).choose
  have hW := fun o => w766233 T hN hc o
  let d : w935068 g M → Derivation ℤ (w660187 g) (w660187 g) :=
    fun c => (T.c : ℤ) • (w340146 f i c).restrictScalars ℤ
  have hd : ∀ c z, d c z = (T.c : w660187 g) * w340146 f i c z := by
    intro c z
    show (T.c : ℤ) • w340146 f i c z = _
    rw [zsmul_eq_mul, Int.cast_natCast]
  have w573381 : ∀ e e' : w935068 g M, w024281 M e ⬝ᵥ ((T.c : w660187 g) • w618183 f i) *ᵥ
      w024281 M e' = (T.c : w660187 g) * w635428 f i (w652560 g • w622018 M e e') := by
    intro e e'
    rw [Matrix.smul_mulVec, dotProduct_smul, w887041, smul_eq_mul]
  refine ⟨(T.c : w660187 g) • w618183 f i, d, fun c j => ?_, fun o c a => ?_, fun c z => ?_, fun o e e' => ?_,
    fun a e e' => ?_⟩
  · rw [hd, w234430, Equiv.apply_symm_apply, w319463, w166610]
    split_ifs
    · rfl
    · simp
  · rw [hd]
    exact mul_mem (Subalgebra.natCast_mem _ _) (w124453 hM h2 (B o) (hW o) f i c a)
  · rw [hd, hd, w309769 f i c c₀ z, mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring
  · rw [w573381]
    obtain ⟨b, hb⟩ := w930141 (hW o) f i ((B o).w312469 hM h2 e e')
    rw [← hb]
    exact mul_mem (Subalgebra.natCast_mem _ _) b.2
  · have key := w949301 hR (T.w693887 a) e e'
    rw [w573381]
    simp only [w841008, hd, w234430, w951241]
    calc (2 : w660187 g) ^ g * w837711 g (w252331 M (T.w693887 a)) ^ 2 *
          ((T.c : w660187 g) * w635428 f i (w652560 g • w622018 M e.1 e'.1))
        = (T.c : w660187 g) * w635428 f i
            (((2 : w660187 g) ^ g * w837711 g (w252331 M (T.w693887 a)) ^ 2) •
              (w652560 g • w622018 M e.1 e'.1)) := by
          simp only [w635071]
          ring
      _ = ∑ c', aeval (fun o : Option (w935068 g M) => o.elim (algebraMap ℂ (w660187 g) (w794249 M))
            fun b => w837711 g (w252331 M b)) (R (T.w693887 a) e e' c') *
              ((T.c : w660187 g) * w635428 f i (w053052 M c')) := by
          rw [key, w895844, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c' _ => ?_
          rw [w635071]
          ring
      _ = _ := (Equiv.sum_comp T.w693887 fun c' => aeval (fun o : Option (w935068 g M) =>
            o.elim (algebraMap ℂ (w660187 g) (w794249 M)) fun b => w837711 g (w252331 M b))
              (R (T.w693887 a) e e' c') * ((T.c : w660187 g) * w635428 f i (w053052 M c'))).symm

end w439130.w611278.w960669.w125629
