import P.M33746
import P.M04731

set_option autoImplicit false
noncomputable section
namespace w837530.B
open Matrix Module Complex w228282 w228282.w753698 w228282.LT.w605654
open w810138 (v460876 w300491 w613553 w238469 Lie w040329)
open w228282.w018871 (w283160 w419421)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g₁ r₁ g r j : ℕ}

section
variable (R : Type) [CommRing R]
def w066881 (g₁ r₁ g r : ℕ) : (v460876 (g₁ + r₁) R × v460876 (g + r) R) →ₐ[R] v460876 ((g₁ + g) + (r₁ + r)) R := AlgHom.ofLinearMap
  ⟨⟨fun p => w496204 p.1 p.2, fun _ _ => (w682522 ..).symm⟩, fun _ _ => (w410701 ..).symm⟩ w544837 fun _ _ => (w600590 ..).symm
theorem v674970 (A B : v460876 0 R) : A = B := Matrix.ext fun i => by rcases i with i | i <;> exact i.elim0
def v356603 (X : Type) [Ring X] [Algebra R X] : X →ₐ[R] v460876 0 R := AlgHom.ofLinearMap 0 (v674970 R _ _) fun _ _ => v674970 R _ _
def v512875 {X Y : Type} [Ring X] [Algebra R X] [Ring Y] [Algebra R Y] (f : (Fin j → X) →ₐ[R] Y) : (Fin (j + 1) → X) →ₐ[R] Y × X :=
  (f.comp (Pi.algHom R _ fun i => Pi.evalAlgHom R _ i.castSucc)).prod (Pi.evalAlgHom R _ (Fin.last j))
def w841755 : (j : ℕ) → (Fin j → v460876 (g + r) R) →ₐ[R] v460876 (g * j + r * j) R
  | 0 => v356603 R _
  | j + 1 => (w066881 R (g * j) (r * j) g r).comp (v512875 R (w841755 j))
def v024928 : (j : ℕ) → (Fin j → v460876 g R) →ₐ[R] v460876 (g * j) R
  | 0 => v356603 R _
  | j + 1 => (w066881 R (g * j) 0 g 0).comp (v512875 R (v024928 j))
variable {R}
theorem w734291 {X : Type} {A B : Fin (j + 1) → X} (h : Fin.init A = Fin.init B) (h' : A (Fin.last j) = B (Fin.last j)) : A = B :=
  funext (Fin.forall_fin_succ'.2 ⟨congrFun h, h'⟩)
theorem w929366 : ∀ j, Function.Injective (w841755 (g := g) (r := r) R j)
  | 0 => fun _ _ _ => Subsingleton.elim _ _
  | j + 1 => fun _ _ h => have := w592851 (g₁ := g * j) (r₁ := r * j) h; w734291 (w929366 j this.1) this.2
theorem w398108 : ∀ j, Function.Injective (v024928 (g := g) R j)
  | 0 => fun _ _ _ => Subsingleton.elim _ _
  | j + 1 => fun _ _ h => have := w592851 (g₁ := g * j) (r₁ := 0) (r := 0) h; w734291 (w398108 j this.1) this.2
theorem w596015 : ∀ j (A : Fin j → v460876 (g + r) R), w238469 (w841755 R j A) → ∀ i, w238469 (A i)
  | 0, _, _ => fun i => i.elim0
  | j + 1, A, h => have := (w177391 (g₁ := g * j) (r₁ := r * j)).1 h; Fin.forall_fin_succ'.2 ⟨w596015 j (Fin.init A) this.1, this.2⟩
theorem w953503 : ∀ j (A : Fin j → v460876 g R), (∀ i, w238469 (A i)) → w238469 (v024928 R j A)
  | 0, _, _ => v674970 R _ _
  | j + 1, A, h => (w177391 (g₁ := g * j) (r₁ := 0) (r := 0)).2 ⟨w953503 j (Fin.init A) fun _ => h _, h _⟩
theorem w950567 (c : R) : ∀ j (A : Fin j → v460876 (g + r) R), (∀ k, w841755 R j A *ᵥ low R (g * j) k = c • low R (g * j) k) →
    ∀ i k, A i *ᵥ low R g k = c • low R g k
  | 0, _, _ => fun i => i.elim0
  | j + 1, A, h => have := (w015647 (g₁ := g * j) (r₁ := r * j) c).1 h; Fin.forall_fin_succ'.2 ⟨w950567 c j (Fin.init A) this.1, this.2⟩
theorem w264034 (A : v460876 (g₁ + r₁) R) (B : v460876 (g + r) R) : w769232 (w496204 A B) = w496204 (r₁ := 0) (r := 0) (w769232 A) (w769232 B) :=
  w231635 (r₁ := 0) (r := 0) fun u v => by
    have w899098 : ∀ u : w613553 g₁ ⊕ w613553 g, Sum.map (Fin.castAdd (n := g₁ + g) (r₁ + r)) (Fin.castAdd (n := g₁ + g) (r₁ + r)) (w950498 g₁ 0 g 0 u) =
        w950498 g₁ r₁ g r (Sum.map (Sum.map (Fin.castAdd r₁) (Fin.castAdd r₁)) (Sum.map (Fin.castAdd r) (Fin.castAdd r)) u) := by
      rintro ((a | a) | (a | a))
      exacts [(congrArg _ ((w011139 _).trans (congrArg Sum.inl (w350908 (r₁ := 0) a)))).trans ((w011139 _).trans (congrArg Sum.inl (w350908 a))).symm,
        (congrArg _ ((w781089 _).trans (congrArg Sum.inr (w350908 (r₁ := 0) a)))).trans ((w781089 _).trans (congrArg Sum.inr (w350908 a))).symm,
        (congrArg _ ((w202190 _).trans (congrArg Sum.inl (w983547 (r := 0) a)))).trans ((w202190 _).trans (congrArg Sum.inl (w983547 a))).symm,
        (congrArg _ ((w180451 _).trans (congrArg Sum.inr (w983547 (r := 0) a)))).trans ((w180451 _).trans (congrArg Sum.inr (w983547 a))).symm]
    refine ((congrArg₂ (w496204 A B) (w899098 u) (w899098 v)).trans ((w580255 ..).trans ?_)).trans (w580255 ..).symm
    rcases u with u | u <;> rcases v with v | v <;> rfl
theorem w295938 : ∀ j (A : Fin j → v460876 (g + r) R), w769232 (w841755 R j A) = v024928 R j fun i => w769232 (A i)
  | 0, _ => v674970 R _ _
  | j + 1, A => (w264034 (w841755 R j (Fin.init A)) _).trans (congrArg (w496204 (r₁ := 0) (r := 0) · _) (w295938 j _))
variable {S : Type} [CommRing S] {f : R → S} (h : f 0 = 0)
include h
theorem w715582 : ∀ j (A : Fin j → v460876 (g + r) R), (w841755 R j A).map f = w841755 S j fun i => (A i).map f
  | 0, _ => v674970 S _ _
  | j + 1, A => (w360105 f h (w841755 R j (Fin.init A)) _).trans (congrArg (w496204 · _) (w715582 j _))
theorem w752266 : ∀ j (A : Fin j → v460876 g R), (v024928 R j A).map f = v024928 S j fun i => (A i).map f
  | 0, _ => v674970 S _ _
  | j + 1, A => (w360105 (r₁ := 0) (r := 0) f h (v024928 R j (Fin.init A)) _).trans (congrArg (w496204 (r₁ := 0) (r := 0) · _) (w752266 j _))
end
theorem w955648 (A : Fin j → v460876 (g + r) ℚ) : toC (w841755 ℚ j A) = w841755 ℂ j fun i => toC (A i) := w715582 Rat.cast_zero j A
theorem w050589 : ∀ j, Function.Injective (w283160 (g := g) (r := r) j)
  | 0 => fun _ _ _ => Subsingleton.elim _ _
  | j + 1 => fun _ _ h => have := fromBlocks_inj.1 ((reindex (w573246 (g * j) (r * j) g r) _).injective h)
    w734291 (w050589 j this.1) this.2.2.2
theorem w047769 : ∀ j (T : Fin j → w300491 (g + r)), w283160 j T ∈ w982834 (g * j) (r * j) → ∀ i, T i ∈ w982834 g r
  | 0, _, _ => fun i => i.elim0
  | j + 1, T, h => have := (w505129 (w283160 j (Fin.init T)) _).1 h; Fin.forall_fin_succ'.2 ⟨w047769 j _ this.1, this.2⟩
theorem w141903 {X : Type} [Ring X] (G : Fin j → X) (i : Fin j) (A : X) :
    G * Pi.single i A - Pi.single i A * G = Pi.single i (G i * A - A * G i) := funext fun k => by
  rcases eq_or_ne k i with rfl | h <;> simp [*]
theorem w547785 (T : w300491 (g + r)) : w240665 ⊥ T = w228282.v804134 T :=
  sup_eq_left.2 (LieSubalgebra.lieSpan_le.2 (by rintro _ ⟨S, h, rfl⟩; simp [(Submodule.mem_bot ℚ).1 h]))
theorem w407162 {𝔩 : Lie (g + r)} {T : w300491 (g + r)} (o : w228282.w496948 𝔩 T) : ∀ Z ∈ v015092 𝔩, w779923 T * Z - Z * w779923 T ∈ v015092 𝔩 :=
  show v015092 𝔩 ≤ (v015092 𝔩).comap (w240050.ad (w779923 T)) from Submodule.span_le.2 (by rintro _ ⟨B, b, rfl⟩; exact o.2.2 B b)

variable (a : w175273.w481439)
include a
theorem w815623 : ∀ j (T : Fin j → w300491 (g + r)), (∀ i, T i ∈ w982834 g r) → w779923 (w283160 j T) = w841755 ℂ j fun i => w779923 (T i)
  | 0, _, _ => v674970 ℂ _ _
  | j + 1, T, h => (w787954 a.l.w751528 (w283160 j (Fin.init T)) _ (w419421 (j + 1) T h)).trans (congrArg (w496204 · _) (w815623 j _ fun _ => h _))
theorem w590036 : ∀ j, ∀ Z ∈ w982834 (g * j) (r * j), ∀ A, w779923 Z = w841755 ℂ j A → ∃ T, w283160 j T = Z
  | 0, _, _, _, _ => ⟨0, Matrix.ext fun i => i.elim0⟩
  | j + 1, Z, m, A, h => by
    obtain ⟨s, T, rfl⟩ := w683382 (g₁ := g * j) (r₁ := r * j) a.l.w751528 m h
    obtain ⟨T', rfl⟩ := w590036 j s ((w505129 s T).1 m).1 _ (w592851 ((w787954 a.l.w751528 s T m).symm.trans h)).1
    exact ⟨Fin.snoc T' T, congrArg₂ w228578 (congrArg _ (Fin.init_snoc ..)) (Fin.snoc_last ..)⟩
theorem v807956 : ∃ 𝔨, ∀ Z, w228282.w668408 𝔨 Z ↔ Z ∈ w982834 (g * j) (r * j) ∧ ∃ T, w283160 j T = Z := by
  obtain ⟨𝔭, h, h'⟩ := (a.l.w556812 (g * j) (r * j)).2.1
  refine ⟨𝔭 ⊓ lieSubalgebraOfSubalgebra ℚ _ (w841755 ℚ j).range, fun Z => ⟨fun o => ?_, ?_⟩⟩
  · obtain ⟨A, e⟩ := (Submodule.span_le (p := LinearMap.range (w841755 ℂ j).toLinearMap)).2 (by
      rintro _ ⟨_, ⟨-, A, rfl⟩, rfl⟩
      exact ⟨_, (w955648 A).symm⟩) o.2.2
    exact ⟨o.1, w590036 a j Z o.1 A e.symm⟩
  · rintro ⟨m, T, rfl⟩
    exact ⟨m, fun A u => (h A).1 u.1, w101330.2 fun f => ⟨w101330.1 (h' _ m).1.2.2 f, _,
      ((congrArg (Matrix.map · f) (w815623 a j T (w047769 j T m))).trans (w715582 f.map_zero j _)).symm⟩⟩
variable {T : Fin j → w300491 (g + r)}
theorem v892529 {𝔩 : Lie (g * j + r * j)} (o : w228282.w496948 𝔩 (w283160 j T)) (i : Fin j) :
    ∃ 𝔨, w228282.w496948 𝔨 (T i) ∧ ∀ A, A ∈ v015092 𝔨 ↔ w841755 ℂ j (Pi.single i A) ∈ v015092 𝔩 := by
  let 𝔨 : Lie (g + r) :=
    { toSubmodule := 𝔩.toSubmodule.comap ((w841755 ℚ j).toLinearMap ∘ₗ LinearMap.single ℚ (fun _ => v460876 (g + r) ℚ) i)
      lie_mem' := fun {A B} u v => by
        have := 𝔩.lie_mem (x := w841755 ℚ j (Pi.single i A)) (y := w841755 ℚ j (Pi.single i B)) u v
        rwa [Ring.lie_def, ← map_mul, ← map_mul, ← map_sub, w141903, Pi.single_eq_same] at this }
  have e : ∀ A, A ∈ v015092 𝔨 ↔ w841755 ℂ j (Pi.single i A) ∈ v015092 𝔩 := fun A => by
    rw [w101330, w101330]
    refine forall_congr' fun f => ?_
    rw [w715582 f.map_zero, show (fun k => ((Pi.single i A : Fin j → _) k).map f) = Pi.single i (A.map f) from
      funext (Pi.apply_single (fun _ (v : v460876 (g + r) ℂ) => v.map f) (fun _ => Matrix.map_zero _ f.map_zero) i A)]
    rfl
  have m := w047769 j T o.1
  refine ⟨𝔨, ⟨m i, fun A u => ?_, fun A u => (e _).2 ?_⟩, e⟩
  · obtain ⟨s, c, t⟩ := o.2.1 (w841755 ℚ j (Pi.single i A)) u
    exact ⟨by simpa only [Pi.single_eq_same] using w596015 j _ s i, c, by simpa only [Pi.single_eq_same] using w950567 c j _ t i⟩
  · have := w407162 o _ ((e _).1 (Submodule.subset_span ⟨A, u, rfl⟩))
    rwa [w815623 a j T m, ← map_mul, ← map_mul, ← map_sub, w141903] at this
theorem w468080 {𝔩 : Lie (g + r)} {T : w300491 (g + r)} (o : w228282.w496948 𝔩 T) {Z} (z : Z ∈ v015092 𝔩) : (1 + I • w779923 T) * Z * (1 - I • w779923 T) ∈ v015092 𝔩 := by
  obtain ⟨-, -, a3⟩ := w240050.w494303 a.l.w751528 o.1
  have := sub_mem ((v015092 𝔩).smul_mem I (w407162 o Z z)) ((v015092 𝔩).smul_mem (2 : ℂ)⁻¹ (w407162 o _ (w407162 o Z z)))
  generalize w779923 T = K at a3 this
  have w560602 : ∀ Y, K * (K * Y) = -Y := fun Y => by rw [← mul_assoc, a3, neg_one_mul]
  convert this using 1
  simp only [mul_sub, sub_mul, add_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul,
    I_mul_I, mul_assoc, a3, w560602, mul_neg]
  module
open w175273.L (o153732 w141864 w174443 w896810) in
theorem up {𝔩 : Lie (g + r)} (o : ∀ i, w228282.w496948 𝔩 (T i)) (d : ∀ i k, w779923 (T i) - w779923 (T k) ∈ v015092 𝔩) :
    w228282.w457948 (w228282.v804134 (w283160 j T) ⊓ o153732 _ _) (w283160 j T) ≤ (g + r) ^ 2 + ∑ i, w228282.w457948 (𝔩 ⊓ w228282.v804134 (T i) ⊓ o153732 g r) (T i) := by
  have m := w419421 j T fun i => (o i).1
  have G := w815623 a j T fun i => (o i).1
  have b := fun i => (a.l.w556812 g r).2.2 _ (o i).1
  have n := fun i A u => (LieSubalgebra.mem_normalizer_iff 𝔩 A).1 (((b i).2.2.2.1 𝔩 (o i).2.1).1 (o i) u)
  let 𝔮 : Lie (g * j + r * j) :=
    { toSubmodule := (w753228 (fun i => (w228282.v804134 (T i)).toSubmodule) 𝔩.toSubmodule).map (w841755 ℚ j).toLinearMap
      lie_mem' := by
        rintro _ _ ⟨A, u, rfl⟩ ⟨B, v, rfl⟩
        refine ⟨A * B - B * A, fun i => ⟨(w228282.v804134 (T i)).lie_mem (u i).1 (v i).1, fun k => ?_⟩, by
          simp only [AlgHom.toLinearMap_apply, map_sub, map_mul, Ring.lie_def]⟩
        convert 𝔩.sub_mem (n k _ (u k).1 _ ((v i).2 k)) (n i _ (v i).1 _ ((u i).2 k)) using 1
        simp only [Ring.lie_def, Pi.sub_apply, Pi.mul_apply, LieSubalgebra.mem_toSubmodule]
        congr! 1
        noncomm_ring }
  have w456038 : w228282.v804134 (w283160 j T) ≤ 𝔮 := sInf_le (w101330.2 fun f => ⟨fun i => (w779923 (T i)).map f, fun i => ⟨w101330.1 (b i).1.2.2 f, fun k =>
    Matrix.map_sub f f.map_sub _ _ ▸ w101330.1 (d i k) f⟩, by rw [G, w715582 f.map_zero]; rfl⟩)
  have w475049 : v015092 (w228282.v804134 (w283160 j T) ⊓ o153732 _ _) ≤ (w753228 (fun i => v015092 (w228282.v804134 (T i) ⊓ o153732 g r)) (v015092 𝔩)).map (w841755 ℂ j).toLinearMap :=
    Submodule.span_le.2 (by
      rintro _ ⟨Z, ⟨u, v⟩, rfl⟩
      obtain ⟨A, w, rfl⟩ := w456038 u
      have z := w398108 j (((w295938 j A).symm.trans ((w141864 a).1 v).2).trans (map_zero _).symm)
      exact ⟨_, fun i => ⟨Submodule.subset_span ⟨_, ⟨(w i).1, (w141864 a).2 ⟨(b i).1.2.1 _ (w i).1, congrFun z i⟩⟩, rfl⟩, fun k =>
        Submodule.subset_span ⟨_, (w i).2 k, Matrix.map_sub _ Rat.cast_sub _ _⟩⟩, (w955648 A).symm⟩)
  have N := w896810 a ((((a.l.w556812 _ _).2.2 _ m).1).w831843 a.l) (w174443 a m)
  have p := fun i => proj (w240050.w494303 a.l.w751528 (o i).1).1 (w240050.w494303 a.l.w751528 (o i).1).2.1
  have P : ∀ A, (1 + I • w779923 (w283160 j T)) * w841755 ℂ j A * (1 - I • w779923 (w283160 j T)) =
      w841755 ℂ j fun i => (1 + I • w779923 (T i)) * A i * (1 - I • w779923 (T i)) := fun A => by
    rw [G, ← map_one (w841755 ℂ j), ← map_smul, ← map_add, ← map_sub, ← map_mul, ← map_mul]; rfl
  have w816711 : (4 : ℂ) ≠ 0 := by norm_num
  have := w745255 ((v015092 (w228282.v804134 (w283160 j T) ⊓ o153732 _ _)).comap (w841755 ℂ j).toLinearMap) (ev (w283160 j T) ∘ₗ (w841755 ℂ j).toLinearMap)
    (fun i => ev (T i) ∘ₗ LinearMap.proj i) (fun i => w481299 (𝔩 ⊓ w228282.v804134 (T i) ⊓ o153732 g r) (T i)) (fun A u => by
      have := (proj (w240050.w494303 a.l.w751528 m).1 (w240050.w494303 a.l.w751528 m).2.1 (w841755 ℂ j A)).1
      rw [P, show (fun i => (1 + I • w779923 (T i)) * A i * (1 - I • w779923 (T i))) = 0 from funext fun i => (p i _).2 (u i), map_zero,
        map_zero] at this
      exact (smul_eq_zero.1 this.symm).resolve_left w816711) fun k A u z i => by
      obtain ⟨B, v, e⟩ := w475049 (w468080 a N u)
      obtain rfl := w929366 j (e.trans (P A))
      have w := (v i).2 k
      dsimp only at w
      rw [(p k (A k)).2 z, sub_zero] at w
      rw [w333653]
      refine ⟨_, Submodule.smul_mem _ (4 : ℂ)⁻¹ (w101330.2 fun f => ⟨⟨w101330.1 w f, (w101330.1 (v i).1 f).1⟩, (w101330.1 (v i).1 f).2⟩), ?_⟩
      rw [map_smul, (p i _).1, inv_smul_smul₀ w816711]; rfl
  rwa [Submodule.map_comp, Submodule.map_comap_eq_of_le (w475049.trans LinearMap.map_le_range), ← w333653, finrank_matrix, finrank_self,
    Fintype.card_fin, mul_one, ← sq] at this
theorem w609088 (m : ∀ i, T i ∈ w982834 g r) : w040329 (v918804 (w283160 j T)) = v024928 ℝ j fun i => w040329 (v918804 (T i)) := by
  have e : ∀ g r, ∀ T ∈ w982834 g r, w769232 (w779923 T) = (w040329 (v918804 T)).map ofReal := fun g r T h => by
    rw [(a.l.w751528 g r T h).2.2.1]
    exact ((a.l.w057649 g r).1 ℂ _ 0 0 _ 0 _ 0 _ 0).2.2.1
  refine Matrix.map_injective ofReal_injective ?_
  dsimp only
  rw [← e _ _ _ (w419421 j T m), w815623 a j T m, w295938, w752266 ofReal_zero]
  exact congrArg _ (funext fun i => e _ _ _ (m i))
end w837530.B
