module
public import P.M85353
public import P.M94049

@[expose] public section

noncomputable section

namespace w439130.w611278.w960669.w125629

open w439130.w611278 w439130.w056416 w439130.v587466 Matrix Complex

variable {g M : ℕ}

def w461154 (f : Frame g M) (i t : w594081 g) : w660187 g :=
  w694211 g * ((w928602 f).updateRow i (Pi.single t 1)).det

def w340146 (f : Frame g M) (i : w594081 g) (a₀ : w935068 g M) :
    Derivation ℂ (w660187 g) (w660187 g) :=
  ∑ t, w461154 f i t • w933318 a₀ t

theorem w504253 (f : Frame g M) (i : w594081 g) (v : w594081 g → w660187 g) :
    w635428 f i v = ∑ t, w461154 f i t * v t := rfl

theorem w878343 (f : Frame g M) (i : w594081 g) (a₀ : w935068 g M) (x : w660187 g) :
    w340146 f i a₀ x = w635428 f i fun t => w933318 a₀ t x := by
  rw [show w340146 f i a₀ x = Derivation.coeFnAddMonoidHom (w340146 f i a₀) x from rfl, w340146, map_sum,
    Finset.sum_apply]
  rfl

theorem w989852 (f : Frame g M) (i : w594081 g) (a₀ : w935068 g M) (F : w034115 g) :
    w340146 f i a₀ (w837711 g F) =
      w837711 g (w637918 (Function.update (fun s => w252331 M (f s)) i F)) := by
  rw [w878343, ← w890965]
  simp only [w432702]

theorem w951241 (f : Frame g M) (i : w594081 g) (a₀ e : w935068 g M) :
    w340146 f i a₀ (w837711 g (w252331 M e)) = w635428 f i (w053052 M e) := by
  rw [w878343]
  simp only [w432702]
  rfl

theorem w319463 (f : Frame g M) (i j : w594081 g) (a₀ : w935068 g M) :
    w340146 f i a₀ (w837711 g (w252331 M (f j))) =
      if i = j then w837711 g (w725268 M f) else 0 := by
  rw [w989852]
  split_ifs with hij
  · subst hij
    rw [Function.update_eq_self]
    rfl
  · rw [w283407 f hij, map_zero]

theorem w124453 {c : ℕ} {B : Type} [CommRing B] [Algebra B (w660187 g)] (hM : 0 < M) (h2 : 2 ∣ M)
    (T : w613031 g M c B)
    (hW : ∀ f : Frame g M, w837711 g (w725268 M f) ∈ (algebraMap B (w660187 g)).range)
    (f : Frame g M) (i : w594081 g) (a₀ a : w935068 g M) :
    w340146 f i a₀ (w907575 M a / w907575 M a₀) ∈ w667821 B (w907575 M) a₀ := by
  have hw := w619729 a₀
  have hmem : ∀ r, w525597 0 M r / w525597 0 M a₀ ∈ w667821 B (w907575 M) a₀ :=
    fun r => w834210 (w907575 M) r a₀
  rw [w878343]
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

theorem w930141 {B : Type} [CommRing B] [Algebra B (w660187 g)]
    (hW : ∀ f : Frame g M, w837711 g (w725268 M f) ∈ (algebraMap B (w660187 g)).range)
    (f : Frame g M) (i : w594081 g) {v : w594081 g → w660187 g} (w573381 : v ∈ w687108 M B) :
    w635428 f i v ∈ (algebraMap B (w660187 g)).range := by
  induction w573381 using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨e, rfl⟩ := hx
    rw [w685317]
    exact hW _
  | zero =>
    simp [w635428]
  | add x y _ _ hx hy =>
    rw [w214080]
    exact add_mem hx hy
  | smul b x _ hx =>
    rw [← algebraMap_smul (w660187 g) b x, w635071]
    exact mul_mem ⟨b, rfl⟩ hx

def w618183 (f : Frame g M) (i : w594081 g) : Matrix (Fin g) (Fin g) (w660187 g) :=
  Matrix.of fun j l => w198085 g * ∑ p : w574215 g, w461154 f i (some p) *
    ((if p.1.1 = l ∧ p.1.2 = j then 1 else 0) + (if p.1.2 = l ∧ p.1.1 = j then 1 else 0))

private theorem w200430 {X : Fin g → Fin g → w660187 g} (a b : Fin g) :
    ∑ j, ∑ l, (if a = l ∧ b = j then (1 : w660187 g) else 0) * X j l = X b a := by
  simp only [ite_and, ite_mul, one_mul, zero_mul]
  simp [Finset.sum_ite_eq, eq_comm]

theorem w345310 (f : Frame g M) (i : w594081 g) (X : Fin g → Fin g → w660187 g) :
    ∑ j, ∑ l, w618183 f i j l * X j l =
      w198085 g * ∑ p : w574215 g, w461154 f i (some p) * (X p.1.2 p.1.1 + X p.1.1 p.1.2) := by
  have h : ∀ j l, w618183 f i j l * X j l = w198085 g * ∑ p : w574215 g, w461154 f i (some p) *
      ((if p.1.1 = l ∧ p.1.2 = j then 1 else 0) * X j l + (if p.1.2 = l ∧ p.1.1 = j then 1 else 0) * X j l) := by
    intro j l
    simp only [w618183, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ => by ring
  have key : ∀ p : w574215 g, ∑ j, ∑ l, w461154 f i (some p) *
      ((if p.1.1 = l ∧ p.1.2 = j then 1 else 0) * X j l + (if p.1.2 = l ∧ p.1.1 = j then 1 else 0) * X j l) =
        w461154 f i (some p) * (X p.1.2 p.1.1 + X p.1.1 p.1.2) := by
    intro p
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [w200430, w200430]
  simp only [h, ← Finset.mul_sum]
  congr 1
  rw [← Finset.sum_congr rfl fun p _ => key p]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_comm

theorem w300432 (f : Frame g M) (i : w594081 g) (u w : Fin g → w660187 g) :
    u ⬝ᵥ w618183 f i *ᵥ w =
      w198085 g * ∑ p : w574215 g, w461154 f i (some p) * (u p.1.2 * w p.1.1 + u p.1.1 * w p.1.2) := by
  rw [← w345310 f i (fun j l => u j * w l)]
  simp only [dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

theorem w913990 (e : w935068 g M) (j : Fin g) :
    w024281 M e j = w652560 g * w941724 {j} M e :=
  map_mul _ _ _

theorem w887041 (f : Frame g M) (i : w594081 g) (e e' : w935068 g M) :
    w024281 M e ⬝ᵥ w618183 f i *ᵥ w024281 M e' =
      w635428 f i (w652560 g • w622018 M e e') := by
  rw [w300432, w504253, Fintype.sum_option, Finset.mul_sum]
  simp only [Pi.smul_apply, w622018, Option.elim_none, Option.elim_some, smul_zero, mul_zero, zero_add,
    smul_eq_mul, w913990]
  exact Finset.sum_congr rfl fun p _ => by ring

private theorem w371425 (D : Derivation ℂ (w660187 g) (w660187 g)) (u : w660187 g)
    {w : w660187 g} (hw : w ≠ 0) : D (u / w) = (w * D u - u * D w) / w ^ 2 := by
  rw [eq_div_iff (pow_ne_zero 2 hw), mul_comm, w597629 D u hw]

theorem w561409 (c c₀ : w935068 g M) (l : Fin g) :
    w895158 l (w907575 M c / w907575 M c₀) /
        (w907575 M c / w907575 M c₀) =
      w205325 c l - w205325 c₀ l := by
  have h1 := w558969 M c
  have h2 := w558969 M c₀
  rw [w371425 _ _ h2, w205325, w205325]
  field_simp

theorem w309769 (f : Frame g M) (i : w594081 g) (c c₀ : w935068 g M) (z : w660187 g) :
    w340146 f i c z = w340146 f i c₀ z - ∑ j, ∑ l, w618183 f i j l *
      (w895158 l (w907575 M c / w907575 M c₀) /
        (w907575 M c / w907575 M c₀) * w895158 j z) := by
  rw [w345310, w878343, w878343, w504253, w504253,
    Fintype.sum_option, Fintype.sum_option]
  simp only [w933318, Option.elim_none, Option.elim_some, Derivation.sub_apply, Derivation.smul_apply,
    Derivation.add_apply, smul_eq_mul, w561409]
  rw [Finset.mul_sum, add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun p _ => by ring

end w439130.w611278.w960669.w125629
