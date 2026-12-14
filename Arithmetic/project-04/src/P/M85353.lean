module
public import P.M23187
public import P.M25607

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

open w439130.w056416 w439130.v587466

section Lift

variable {M : ℕ}

variable {B : Type} [CommRing B] [Algebra B (w660187 g)]

def w205325 (a₀ : w935068 g M) (j : Fin g) : w660187 g :=
  w895158 j (w907575 M a₀) / w907575 M a₀

def w933318 (a₀ : w935068 g M) (t : w594081 g) : Derivation ℂ (w660187 g) (w660187 g) :=
  t.elim (w188323 none) fun p => w188323 (some p) - w198085 g •
    (w205325 a₀ p.1.1 • w895158 p.1.2 + w205325 a₀ p.1.2 • w895158 p.1.1)

theorem w432702 (a₀ : w935068 g M) (t : w594081 g) (F : w034115 g) :
    w933318 a₀ t (w837711 g F) =
      w837711 g (w999892.w459871 (w144373 g) (Pi.single t 1) F) := by
  cases t with
  | none => exact w581197 none F
  | some p =>
    simp only [w933318, Option.elim_some, Derivation.sub_apply, Derivation.smul_apply, Derivation.add_apply,
      w306133, smul_zero, add_zero, sub_zero, w581197]

private theorem w371425 (D : Derivation ℂ (w660187 g) (w660187 g)) (u : w660187 g)
    {w : w660187 g} (hw : w ≠ 0) : D (u / w) = (w * D u - u * D w) / w ^ 2 := by
  rw [eq_div_iff (pow_ne_zero 2 hw), mul_comm, w597629 D u hw]

theorem w064077 (a₀ a : w935068 g M) (t : w594081 g) :
    w933318 a₀ t (w907575 M a / w907575 M a₀) =
      ((w525597 0 M a₀ ^ 2)⁻¹ • ((w652560 g)⁻¹ • w969523 M a a₀) -
        (w525597 0 M a / w525597 0 M a₀ / w525597 0 M a₀ ^ 2) •
          ((w652560 g)⁻¹ • w969523 M a₀ a₀)) t := by
  have hw := w619729 a₀
  have hκ := w062646 (g := g)
  simp only [w378801, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  cases t with
  | none =>
    simp only [w933318, w969523, Option.elim_none]
    rw [w371425 _ _ hw, w088778, w088778]
    field_simp
    ring
  | some p =>
    have h1 : ∀ j (e : w935068 g M), w895158 j (w525597 0 M e) = w525597 {j} M e :=
      fun j e => w770388 j 0 e
    have h2 : ∀ e : w935068 g M, w188323 (some p) (w525597 0 M e) =
        w198085 g * w525597 {p.1.1, p.1.2} M e := fun e => w316774 p 0 e
    simp only [w933318, w969523, Option.elim_some, Derivation.sub_apply, Derivation.smul_apply,
      Derivation.add_apply, smul_eq_mul, w205325, w378801]
    rw [w371425 _ _ hw, w371425 _ _ hw, w371425 _ _ hw, h1, h1, h1, h1, h2, h2, w265675,
      w265675]
    field_simp
    ring

def w694211 (g : ℕ) : w660187 g :=
  w837711 g (((2 * Real.pi * I) ^ Fintype.card (w574215 g))⁻¹ • w969531 g ^ (2 * g + 3))

def w928602 (f : Frame g M) : Matrix (w594081 g) (w594081 g) (w660187 g) :=
  Matrix.of fun s t => w053052 M (f s) t

def w635428 (f : Frame g M) (i : w594081 g) (v : w594081 g → w660187 g) : w660187 g :=
  ∑ t, w694211 g * ((w928602 f).updateRow i (Pi.single t 1)).det * v t

theorem w671690 (f : Frame g M) (i : w594081 g) (v : w594081 g → w660187 g) :
    w635428 f i v = w694211 g * ((w928602 f).updateRow i v).det := by
  have h : v = ∑ t, v t • (Pi.single t 1 : w594081 g → w660187 g) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [h, ← Matrix.cramer_transpose_apply, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.cramer_transpose_apply,
    w635428, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

theorem w214080 (f : Frame g M) (i : w594081 g) (v w : w594081 g → w660187 g) :
    w635428 f i (v + w) = w635428 f i v + w635428 f i w := by
  simp only [w635428, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem w279667 (f : Frame g M) (i : w594081 g) (v w : w594081 g → w660187 g) :
    w635428 f i (v - w) = w635428 f i v - w635428 f i w := by
  simp only [w635428, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem w635071 (f : Frame g M) (i : w594081 g) (u : w660187 g) (v : w594081 g → w660187 g) :
    w635428 f i (u • v) = u * w635428 f i v := by
  simp only [w635428, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

theorem w890965 (f : Frame g M) (i : w594081 g) (F : w034115 g) :
    w635428 f i (fun t => w837711 g (w999892.w459871 (w144373 g) (Pi.single t 1) F)) =
      w837711 g (w637918 (Function.update (fun s => w252331 M (f s)) i F)) := by
  have hA : (Matrix.of fun s t : w594081 g => w999892.w459871 (w144373 g) (Pi.single t 1)
      (Function.update (fun s => w252331 M (f s)) i F s)) =
      (Matrix.of fun s t : w594081 g => w999892.w459871 (w144373 g) (Pi.single t 1) (w252331 M (f s))).updateRow
        i fun t => w999892.w459871 (w144373 g) (Pi.single t 1) F := by
    ext s t
    by_cases hs : s = i
    · subst hs
      simp
    · simp [hs]
  rw [w671690, w637918, w999892.v882934, hA, ← smul_mul_assoc, map_mul, AlgHom.map_det,
    AlgHom.mapMatrix_apply, Matrix.map_updateRow]
  rfl

theorem w685317 (f : Frame g M) (i : w594081 g) (e : w935068 g M) :
    w635428 f i (w053052 M e) = w837711 g (w725268 M (Function.update f i e)) := by
  have h : Function.update (fun s => w252331 M (f s)) i (w252331 M e) =
      fun s => w252331 M (Function.update f i e s) := by
    funext s
    by_cases hs : s = i
    · subst hs
      simp
    · simp [hs]
  rw [w725268, ← h, ← w890965]
  rfl

theorem w186829 (hW : ∀ f : Frame g M, w837711 g (w725268 M f) ∈
      (algebraMap B (w660187 g)).range) (f : Frame g M) (i : w594081 g) {a₀ : w935068 g M}
    {v : w594081 g → w660187 g} (w573381 : v ∈ w687108 M B) :
    w635428 f i v ∈ w667821 B (w907575 M) a₀ := by
  induction w573381 using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨e, rfl⟩ := hx
    obtain ⟨b, hb⟩ := hW (Function.update f i e)
    rw [w685317, ← hb]
    exact Subalgebra.algebraMap_mem _ b
  | zero =>
    simp [w635428]
  | add x y _ _ hx hy =>
    rw [w214080]
    exact add_mem hx hy
  | smul b x _ hx =>
    rw [← algebraMap_smul (w660187 g) b x, w635071]
    exact mul_mem (Subalgebra.algebraMap_mem _ b) hx

theorem w177204 (hW : ∀ f : Frame g M, w837711 g (w725268 M f) ∈
      (algebraMap B (w660187 g)).range) (f : Frame g M) (i : w594081 g) {a₀ : w935068 g M}
    {u : w660187 g} (hu : ∀ a b, u * w525597 0 M a * w525597 0 M b ∈ w667821 B (w907575 M) a₀)
    {v : w594081 g → w660187 g} (w573381 : v ∈ w246261 M B) :
    w635428 f i (u • v) ∈ w667821 B (w907575 M) a₀ := by
  induction w573381 using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, b, w, hw, rfl⟩ := hx
    rw [smul_smul, w635071, ← mul_assoc]
    exact mul_mem (hu a b) (w186829 hW f i hw)
  | zero =>
    simp [w635428]
  | add x y _ _ hx hy =>
    rw [smul_add, w214080]
    exact add_mem hx hy
  | smul b x _ hx =>
    rw [smul_comm, ← algebraMap_smul (w660187 g) b, w635071]
    exact mul_mem (Subalgebra.algebraMap_mem _ b) hx

end Lift

theorem w613031.w415753 {M c : ℕ} {B : Type} [CommRing B] [Algebra B (w660187 g)] (hM : 0 < M) (h2 : 2 ∣ M)
    (T : w613031 g M c B)
    (hW : ∀ f : Frame g M, w837711 g (w725268 M f) ∈ (algebraMap B (w660187 g)).range)
    (f : Frame g M) (i : w594081 g) (a₀ : w935068 g M) :
    ∃ E : Derivation ℂ (w660187 g) (w660187 g),
      (∀ F : w034115 g, E (w837711 g F) =
        w837711 g (w637918 (Function.update (fun s => w252331 M (f s)) i F))) ∧
      ∀ a, E (w907575 M a / w907575 M a₀) ∈ w667821 B (w907575 M) a₀ := by
  let E : Derivation ℂ (w660187 g) (w660187 g) :=
    ∑ t, (w694211 g * ((w928602 f).updateRow i (Pi.single t 1)).det) • w933318 a₀ t
  have hE : ∀ x, E x = w635428 f i fun t => w933318 a₀ t x := by
    intro x
    rw [show E x = Derivation.coeFnAddMonoidHom E x from rfl, map_sum, Finset.sum_apply]
    rfl
  refine ⟨E, fun F => ?_, fun a => ?_⟩
  · rw [hE, ← w890965]
    simp only [w432702]
  · have hw := w619729 a₀
    have hmem : ∀ r, w525597 0 M r / w525597 0 M a₀ ∈ w667821 B (w907575 M) a₀ :=
      fun r => w834210 (w907575 M) r a₀
    rw [hE]
    simp only [w064077]
    rw [show (fun t => ((w525597 0 M a₀ ^ 2)⁻¹ • ((w652560 g)⁻¹ • w969523 M a a₀) -
        (w525597 0 M a / w525597 0 M a₀ / w525597 0 M a₀ ^ 2) •
          ((w652560 g)⁻¹ • w969523 M a₀ a₀)) t) = _ from rfl, w279667]
    refine sub_mem (w177204 hW f i (fun r q => ?_) (T.w764356 hM h2 a a₀))
      (w177204 hW f i (fun r q => ?_) (T.w764356 hM h2 a₀ a₀))
    · rw [show (w525597 0 M a₀ ^ 2)⁻¹ * w525597 0 M r * w525597 0 M q =
          w525597 0 M r / w525597 0 M a₀ * (w525597 0 M q / w525597 0 M a₀) by
        field_simp]
      exact mul_mem (hmem r) (hmem q)
    · rw [show w525597 0 M a / w525597 0 M a₀ / w525597 0 M a₀ ^ 2 * w525597 0 M r *
          w525597 0 M q = w525597 0 M a / w525597 0 M a₀ *
            (w525597 0 M r / w525597 0 M a₀) * (w525597 0 M q / w525597 0 M a₀) by
        field_simp]
      exact mul_mem (mul_mem (hmem a) (hmem r)) (hmem q)

end w439130.w611278
