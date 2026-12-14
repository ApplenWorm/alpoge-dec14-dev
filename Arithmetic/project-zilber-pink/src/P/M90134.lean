import P.M34195
import P.M35742
import P.M26155
import P.M53712

set_option autoImplicit false
noncomputable section
namespace w581521.w167885.w928675
open Matrix MvPolynomial NumberField w581521.w933418 Subring w128585 w934757
variable {D : w063846} {C : D.v410370} {s : v088177} {K : w559729} (W : w128585 D C s K) {p : ℕ} (v : v921748 p) (j : Fin W.n) (𝓗 : Set (w427199 D.n ℚ))

def w737117 (Ψ : W.F ≃+* W.F) (β β' : w427199 D.n ℚ) : Prop := ∃ σ y y' u u', v821721 v.V σ ∧ C.w180751 σ y y' u ∧ C.w180751 σ (v159054 β y) (v159054 β' y') u' ∧
  w502244 u u' β β' ∧ W.w696799 σ u Ψ
def w274090 : Subring (𝓗 → W.F) where
  carrier := {q | ∀ Ψ (β β' : 𝓗), w737117 W v Ψ β β' → Ψ (q β) = q β'}
  mul_mem' := fun u w Ψ β β' h => (map_mul Ψ _ _).trans (congrArg₂ _ (u Ψ β β' h) (w Ψ β β' h))
  one_mem' := fun Ψ _ _ _ => map_one Ψ
  add_mem' := fun u w Ψ β β' h => (map_add Ψ _ _).trans (congrArg₂ _ (u Ψ β β' h) (w Ψ β β' h))
  zero_mem' := fun Ψ _ _ _ => map_zero Ψ
  neg_mem' := fun u Ψ β β' h => (map_neg Ψ _).trans (congrArg _ (u Ψ β β' h))
def w196408 : Subring (𝓗 → W.F) := w274090 W v 𝓗 ⊓ ⨅ β, (W.w473227 (W.S j ⊔ w220534 W.F ⊤)).comap (Pi.evalRingHom _ β)
variable {W v j 𝓗} {σ : ℂ ≃+* ℂ} {x x' y y' : w295602 D.n ℝ} {u w : ℕ → w427199 D.n ℤ} {Ψ : W.F ≃+* W.F} {a a' : W.F} {M M' d e : ℕ}
  {α α' : w427199 D.n ℚ} {β β' : 𝓗} {γ : w473129 D.n} {q : 𝓗 → W.F} {j' : Fin W.n} {z : ℂ}
theorem w276729 : q ∈ w196408 W v j 𝓗 ↔ q ∈ w274090 W v 𝓗 ∧ ∀ β, q β ∈ W.w473227 (W.S j ⊔ w220534 W.F ⊤) := and_congr_right' mem_iInf
theorem w992670 : z ∈ w332507 v ↔ ∀ σ, v821721 v.V σ → σ z = z := by simp [w332507, mem_iInf]
variable (W v) in
def v027078 : Subfield W.F := { w220534 W.F (w332507 v) with
  inv_mem' := fun _ ⟨c, m, e⟩ => ⟨c⁻¹, w992670.2 fun σ h => (map_inv₀ σ _).trans (congrArg _ (w992670.1 m σ h)), e ▸ map_inv₀ _ c⟩ }
theorem w971881 (h : C.w180751 σ x x' w) (h' : C.w180751 σ y y' u) (c : w217210 M (w M) (u M)) (m : 0 < M) (l : M' ∣ M) : w217210 M' (w M') (u M') :=
  w917721 (w668018 h m l) (w917721 (w825642 l c) (w125699 (w668018 h' m l)))
theorem w046036 {O} (m : a ∈ w220534 W.F O) : IsAlgebraic ℤ a := let ⟨c, _, e⟩ := m; e ▸ (w119897 c).algHom (algebraMap w340002 W.F).toIntAlgHom
theorem w656369 (t : Stab v C e 𝓗) (h : w737117 W v Ψ β α') : α' ∈ 𝓗 := let ⟨σ, _, _, _, _, a, b, c, d, _⟩ := h; (t _ β.2).2.2 σ _ _ _ _ _ _ a b c d
theorem w141315 {r : w295602 D.n ℚ} (h : D.w046811 y *ᵥ (Rat.cast ∘ r) = 0) : w234091.w776185 D y r := Complex.ofReal_injective.comp_left (by
  have := w704916.P.w101144 Complex.ofRealHom (ad D.L ℝ y) (w729349 r)
  rw [w704916.P.w600122] at this
  exact this.trans (h.trans (funext fun _ => rfl)))

variable {l N : ℕ} {H : w692049.w555103 s.N l} (A : W.w706838 H N)
include A
theorem w729154 (t : W.w696799 σ u Ψ) (m : C.w180751 σ y y' u) (k : w143928 M) (h : W.w773707 σ M (u M) a a') : Ψ a = a' := by
  obtain ⟨b, rfl⟩ := Ψ.surjective a'
  obtain ⟨M', k', n⟩ := A.w441847 b
  refine congrArg Ψ (A.ext' ∅ fun x z z' _ e e' => σ.injective ?_)
  have o := mul_pos k.1 k'.1
  obtain ⟨x', w, g, c⟩ := w178232 m o (k.2.mul_right _) e.1
  exact (h _ _ _ _ g (w971881 g m c o (dvd_mul_right _ _)) e).v584265 ((t.lv M' k' b).2 n _ _ _ _ g (w971881 g m c o (dvd_mul_left _ _)) e')
theorem w838996 (w754151 : w397094) (k : w940399 D D d α) (k' : w940399 D D d α') (m : w737117 W v Ψ α α') (h : ∀ σ x x' w w' z, v821721 v.V σ → C.w180751 σ x x' w →
    C.w180751 σ (v159054 α x) (v159054 α' x') w' → w502244 w w' α α' → W.w820043 x a z → W.w820043 x' a' (σ z)) : Ψ a = a' := by
  obtain ⟨σ, y, y', u, u', c, m, m', g, t⟩ := m
  have o : 0 < 3 * d ^ 2 := by have := k.1; positivity
  refine w729154 A t m ⟨o, dvd_mul_right _ _⟩ fun x x' w z n b => ?_
  obtain ⟨E, e⟩ := (w991203.1 k).2.2.2.2.1
  obtain ⟨E', e'⟩ := (w991203.1 k').2.2.2.2.1
  obtain ⟨w', n', g', -⟩ := (w754151 D C σ d α x x' w k n).2.2 α' E E' (u' _) 3 k' e e' w218894 (w917721 (w125699 (w668018 m' o (dvd_mul_right _ _)))
    (C.wf _ _ _ _ m').2.2.1) (w917721 (((w754151 D C σ d α y y' u k m).2.1 _ _ _ _ m' g).2.2.2 E E' e e' _ o) (w204442 w608540 (w125699 b)))
  exact h σ x x' w w' z c n n' g'
theorem w132644 (f : v050344 K σ) (t : W.w696799 σ u Ψ) : ∀ a ∈ W.S j, Ψ a = a := by
  have k : ∀ a, W.κ a ∈ Ψ.toRingHom.eqLocus (.id _) := fun a => let ⟨c, e, _, u⟩ := A.w927159 a
    u ▸ t.cs c c (e ▸ (f _ (a : K).2).symm)
  exact (A.w842204 (S := Ψ.toRingHom.eqLocus (.id _))).2 ⟨⟨k, t.fx _⟩, by simp, (map_inv₀ Ψ _).trans (congrArg _ (v132512 k (t.fx _) _))⟩
theorem w288579 (k : w940399 D D d α) (m : γ ∈ D.w499190 3) : ∃ Ψ, w737117 W v Ψ α (w277309 γ.1 * α) ∧ ∀ a, Ψ a = a := by
  obtain ⟨y, n, -⟩ := A.den ∅
  have g := w291326 (C := C) (one_mem _) n
  obtain ⟨Ψ, t⟩ := A.act _ _ _ _ (fun _ _ => rfl) g
  obtain ⟨E, e⟩ := (w991203.1 k).2.2.2.2.1
  refine ⟨Ψ, ⟨_, _, _, _, fun _ => γ.1, fun _ _ => Iff.rfl, g, ?_, ⟨d, E, γ.1 * E, k.1, e, (w418333 _ _).trans (by rw [e, mul_smul_comm]),
    fun _ _ => by simpa using w608540⟩, t⟩, fun a => ?_⟩
  · rw [v834731, w354353, w149260]; exact w291326 m (w711136 k n)
  obtain ⟨M, o, i⟩ := A.w441847 a
  refine w729154 A t g o fun x x' w z n b h => ?_
  obtain ⟨δ, f, rfl, c⟩ := (C.one x h.1 _ _).1 n
  exact A.w444696 (w257436.2 ⟨(w257436.1 f).1, w917721 (w125699 (c M o.1)) b⟩) i h
theorem w176341 (m : x ∈ D.X) : ∃ j, W.S j ≤ W.L x := by
  obtain ⟨i, n⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne x m)
  obtain ⟨T, t, n'⟩ := (C.base 3 three_pos dvd_rfl).1.model.w344779 x m
  have i0 := ((A.reg x m i).1 n).1
  obtain ⟨a, k, b, e⟩ := A.w511153 T t i i0
  have w314287 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 A.fin.2.2.1.ne'
  have f : ∀ P, eval₂ W.κ (W.f i) P ∈ W.L x := v132512 (fun a => (A.w289787 m a).v509008) fun l => (A.w674406 m n l).v509008
  by_contra! h
  have z : ∀ j, W.ev x ⟨_, f (W.U j)⟩ = 0 := fun j => by_contra fun o => h j (A.w675509.ge.trans (A.w262106 w150567 i0
    (fun a => (A.w289787 m a).v509008) (A.v308409 (w850069 m N) w314287).v509008 (fun l => (A.w674406 m n l).v509008) (A.v308409 (w464624 m _) o).v509008))
  have g : W.w820043 x (∏ l ∈ T, W.f i l) (∏ l ∈ T, C.θ 3 x l / C.θ 3 x i) :=
    Finset.prod_hom_rel (r := W.w820043 x) (w328476 m) fun l _ _ h => (A.w674406 m n l).mul h
  have := (e ▸ ((w850069 m N).pow a).mul (g.pow k)).v584265 (w799733 m _ fun j _ => eval₂_mul W.κ _ ▸ (w464624 m ⟨_, f (b j)⟩).mul (w464624 m ⟨_, f (W.U j)⟩))
  simp only [z, mul_zero, Finset.sum_const_zero, Finset.prod_div_distrib, Finset.prod_const] at this
  exact mul_ne_zero (pow_ne_zero _ w314287) (pow_ne_zero _ (div_ne_zero n' (pow_ne_zero _ n))) this
theorem w548118 (k : w940399 D D d α) (m : y ∈ D.X) (l : W.S j ≤ W.L y) (l' : W.S j' ≤ W.L (v159054 α y)) : ∃ z ≠ 0, W.w820043 y (W.h (W.i j) j' α) z := by
  obtain ⟨e, u⟩ := A.w037540 k (W.i j) j'
  obtain ⟨a, b⟩ := (A.val d α k (W.i j) (W.i j')).2 y m
  have n := A.w889826 m l
  have g := w464624 (w711136 k m) ⟨_, l' (A.w612190 j')⟩
  exact ⟨_, mul_ne_zero (pow_ne_zero _ (div_ne_zero (A.w889826 g.1 l') (mul_ne_zero (pow_ne_zero _ a) n)))
    (g.v164908 (A.gen j').2.1 (l' (A.w842204.1 le_rfl).2.2)), u ▸ ((b n).1.pow e).mul ((A.pull d α k y m _ _).2 g)⟩
theorem w750049 (b) (m : a ∈ W.S j) : W.d j b a ∈ W.S j := (A.w368920 j).2.2.2.1 b ⟨a, m⟩ ▸ ((W.P j).d b ⟨a, m⟩).2

variable (t : Stab v C e 𝓗)
include t
theorem w708060 (β : 𝓗) (m : γ ∈ D.w499190 3) : w277309 γ.1 * β.1 ∈ 𝓗 := let ⟨_, h, _⟩ := w288579 (v := v) A (t _ β.2).1 m; w656369 t h
theorem w537428 (h : q ∈ w274090 W v 𝓗) (m : γ ∈ D.w499190 3) (e : β'.1 = w277309 γ.1 * β.1) : q β' = q β :=
  let ⟨Ψ, k, i⟩ := w288579 (v := v) A (t _ β.2).1 m; (h Ψ β β' (e ▸ k)).symm.trans (i _)
variable (W v 𝓗) in
abbrev w056596 : Set (w274090 W v 𝓗 →+* W.F) := Set.range fun β => (Pi.evalRingHom _ β).comp (w274090 W v 𝓗).subtype
theorem w199528 (w777486 : w062823) : (w056596 W v 𝓗).Finite := by
  obtain ⟨E, h⟩ := (w777486 D).2.2.1 (p ^ e) 3 w218894
  refine ((E.finite_toSet.preimage (f := fun β : 𝓗 => β.1) Subtype.val_injective.injOn).image fun β =>
    (Pi.evalRingHom _ β).comp (w274090 W v 𝓗).subtype).subset (Set.range_subset_iff.2 fun β => ?_)
  obtain ⟨α, m, γ, k, u⟩ := h β (t _ β.2).1
  have : w277309 γ⁻¹.1 * β.1 = α := by rw [u, ← mul_assoc, ← w697218, inv_mul_cancel, Units.val_one, w086039, one_mul]
  exact ⟨⟨α, this ▸ w708060 A t β (inv_mem k)⟩, m, RingHom.ext fun q => (w537428 A t q.2 k u).symm⟩
theorem w911621 (l) : (fun β => W.ζ β.1 l / W.ζ 1 (W.i j)) ∈ w196408 W v j 𝓗 := w276729.2 ⟨fun _ β β' ⟨_, _, _, _, _, _, _, m, k, h⟩ =>
  h.hk _ _ _ _ _ _ (t _ β.2).1 (t _ β'.2).1 m k _ _, fun β => w768119 A.w112907 (A.val _ _ (t _ β.2).1 _ _).1⟩
omit t
variable (V : W.w022746 N v)
include V
theorem w537917 (h : v821721 v.V σ) : v050344 K σ := by
  have := A.fin.1
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 V.pr.1.ne_zero
  have al : ∀ a ∈ K, IsAlgebraic ℚ a := fun a m => (IsAlgebraic.of_finite ℚ (⟨a, m⟩ : K)).algHom K.val
  have k : ∀ a ∈ K, a ∈ v.V → σ a = a := fun a m m' => sub_eq_zero.1 (congrArg Subtype.val (v750018 (a := ⟨_, sub_mem ((h a (al a m)).2 m') m'⟩)
    V.pr.2.2.1.toIsHausdorff fun k => by
      obtain ⟨z, u⟩ := v162668 V.pr.1.ne_zero V.pr.2.2.2 m m' k
      exact ⟨⟨_, sub_mem ((h _ (al _ (div_mem (sub_mem m (intCast_mem K z)) (pow_mem (natCast_mem K p) k)))).2 u) u⟩,
        Subtype.ext (by simp; field_simp; ring)⟩))
  exact fun a m => (v.V.mem_or_inv_mem a).elim (k a m) fun u => inv_injective ((map_inv₀ σ a).symm.trans (k _ (inv_mem m) u))
theorem w768189 (m : a ∈ W.S j ⊔ w220534 W.F (w332507 v)) : (fun _ => a) ∈ w196408 W v j 𝓗 := w276729.2 ⟨fun Ψ _ _ ⟨σ, _, _, _, _, c, _, _, _, h⟩ =>
  sup_le (c := Ψ.toRingHom.eqLocus (.id _)) (w132644 A (w537917 A V c) h) (w647731 fun z k => h.cs z z (w992670.1 k σ c).symm) m,
  fun _ => w708049 (sup_le_sup_left (w658033 le_top) _ m)⟩
theorem w361833 (reg : w672629) (b) (m : q ∈ w196408 W v j 𝓗) : (fun β => W.d j b (q β)) ∈ w196408 W v j 𝓗 := by
  refine w276729.2 ⟨fun Ψ β β' h => ?_, fun β => (reg _ _ _ _ W _ H N A j j).1 b _ ((w276729.1 m).2 β)⟩
  have k : w132905 Ψ.toRingHom fun a => Ψ (W.d j b a) - W.d j b (Ψ a) := ⟨fun _ _ => by simp; ring, fun _ _ => by simp; ring⟩
  obtain ⟨σ, _, _, _, _, c, _, _, _, g⟩ := id h
  have f := w132644 (j := j) A (w537917 A V c) g
  have l : W.S j ⊔ w220534 W.F ⊤ ≤ w595371 k := sup_le (fun a u => sub_eq_zero.2 (by rw [f a u, f _ (w750049 A b u)])) fun a u => w680711 k (w046036 u)
  exact (sub_eq_zero.1 (k.v784864 (A := ↥(W.S j ⊔ w220534 W.F ⊤)) Ψ.injective (fun a => l a.2) (IsIntegral.isAlgebraic ((w276729.1 m).2 β)))).trans
    (congrArg _ (m.1 Ψ β β' h))
theorem v467982 (reg : w672629) (m : a ∈ W.w473227 (W.S j ⊔ w220534 W.F ⊤)) (h : ∀ σ y y' u Ψ, v821721 v.V σ → C.w180751 σ y y' u → W.w696799 σ u Ψ → Ψ a = a) :
    a ∈ W.S j ⊔ w220534 W.F (w332507 v) := by
  have w166225 : a ∈ W.v080436 3 := w002804.2 fun γ k => (A.ext fun y z e => (A.w355939 k e.1).2 (by
    have g := w291326 (C := C) k e.1
    obtain ⟨Ψ, t⟩ := A.act _ _ _ _ (fun _ _ => rfl) g
    obtain ⟨M, o, i⟩ := A.w441847 a
    exact h _ _ _ _ Ψ (fun _ _ => Iff.rfl) g t ▸ (t.lv M o a).2 i _ _ _ _ g w608540 e)).symm
  obtain ⟨r, r'⟩ := (reg _ _ _ _ W _ H N A j j).2.2 1 1 w150567
  obtain ⟨n, k⟩ := (r' ⊤ r).2.2.2.2 a ⟨w166225, w768119 (sup_le_sup_right le_sup_left _) m⟩
  refine v588094 (G := v821721 v.V) (fun _ _ => Iff.rfl) (fun σ τ b c x g => (c _ (g.algHom σ.toRingHom.toRatAlgHom)).trans (b x g))
    (fun _ => w992670.2) (w141192 (le_sup_left (a := W.S j) (A.w612190 j)) (A.gen j).2.1 le_rfl (le_sup_left (a := W.S j) (A.w842204.1 le_rfl).2.2)
      ⟨_, sup_le le_sup_left ((A.w225675 _).trans A.w112907) k⟩) fun σ c => ?_
  obtain ⟨y, o, -⟩ := A.den ∅
  have f := w537917 A V c
  obtain ⟨y', u, g, -⟩ := (C.ex 3 σ three_pos dvd_rfl (f _ A.fin.2.1)).1 y o
  obtain ⟨Ψ, t⟩ := A.act _ _ _ _ f g
  exact ⟨Ψ.toRingHom, w132644 A f t, fun z => t.cs z _ rfl, h _ _ _ _ _ c g t⟩
include t
theorem w149634 (j') : (fun β => W.h (W.i j) j' β.1) ∈ w196408 W v j 𝓗 := by
  convert eval₂_mem (f := (Pi.constRingHom 𝓗 W.F).comp W.κ) (p := W.U j') (fun _ _ => w768189 A V (le_sup_left (a := W.S j) (A.w011437 _)))
    (w911621 A t) using 1
  exact _root_.funext fun β => (eval₂_comp_left (Pi.evalRingHom (fun _ => W.F) β) ((Pi.constRingHom 𝓗 W.F).comp W.κ)
    (fun l β => W.ζ β.1 l / W.ζ 1 (W.i j)) (W.U j')).symm
variable (w777486 : w062823) (w754151 : w397094) (reg : w672629) (w043961 : w749992)
include w777486 w754151 reg w043961
theorem w239801 (j') : (∀ a b, (fun β => W.c j j' β.1 a b) ∈ w109143 (w149634 (j := j) A t V j') ∧ (fun β => (W.c j j' β.1)⁻¹ a b) ∈
    w109143 (w149634 (j := j) A t V j')) ∧ ∀ a ∈ W.S j', (fun β => W.π β.1 a) ∈ w109143 (w149634 (j := j) A t V j') := by
  have r := fun β : 𝓗 => let ⟨r, r'⟩ := (reg _ _ _ _ W _ H N A j j').2.2 _ _ (t _ β.2).1; r' ⊤ r
  have h := w276729.1 (w149634 (j := j) A t V j')
  have k : ∀ q ∈ w274090 W v 𝓗, (∀ β, q β ∈ W.v080436 (3 * (p ^ e) ^ 2) ⊓ W.w473227 (W.S j ⊔ W.pS β.1 (W.S j') ⊔ w220534 W.F ⊤)) →
      q ∈ w109143 (w149634 (j := j) A t V j') := fun q m i => by
    have := (w199528 A t w777486).to_subtype
    obtain ⟨n, o⟩ := w900945 (L := W.w473227 (W.S j ⊔ w220534 W.F ⊤)) (h := fun b : w056596 W v 𝓗 => b.1 ⟨_, h.1⟩) (a := fun b => b.1 ⟨q, m⟩)
      (by rintro ⟨_, β, rfl⟩; exact h.2 β) (by
        rintro ⟨_, β, rfl⟩
        obtain ⟨n, o⟩ := (r β).2.2.2.2 _ (i β)
        exact ⟨_, sup_le (le_sup_left.trans w708049) (inf_le_right.trans (w768119 A.w112907)) o⟩)
    exact ⟨n, w276729.2 ⟨mul_mem (pow_mem h.1 n) m, fun β => o ⟨_, β, rfl⟩⟩⟩
  have c : ∀ a b, (fun β => W.c j j' β.1 a b) ∈ w274090 W v 𝓗 := fun a b Ψ β β' m => w838996 A w754151 (t _ β.2).1 (t _ β'.2).1 m
    fun σ x x' w w' z c n n' g => (w043961 _ _ _ _ W _ H N A j j' σ _ _ _ x x' w w' (w537917 A V c) (t _ β.2).1 n n' g).2.1 a b z
  refine ⟨fun a b => ⟨k _ (c a b) fun β => ((r β).1 a b).2, k _ (fun Ψ β β' m => ?_) fun β => ((r β).1 a b).1⟩,
    fun a m => k _ (fun Ψ β β' o => w838996 A w754151 (t _ β.2).1 (t _ β'.2).1 o fun σ x x' w w' z c n n' g f => ?_) fun β => (r β).2.2.2.1 ⟨a, m, rfl⟩⟩
  · exact congrFun₂ ((w769529 Ψ.toRingHom (A.hk j j' _ _ (t _ β.2).1).1.lie.1).trans (congrArg _ (Matrix.ext fun a b => c a b Ψ β β' m))) a b
  obtain ⟨Φ, o⟩ := A.act _ _ _ _ (w537917 A V c) n'
  exact (A.pull _ _ (t _ β'.2).1 _ (C.wf _ _ _ _ n).2.1 _ _).2 (w132644 A (w537917 A V c) o a m ▸
    (o.lv 3 w218894 a).2 (A.w936024 dvd_rfl m) _ _ _ _ n' w608540 ((A.pull _ _ (t _ β.2).1 _ f.1 _ _).1 f))
theorem w892642 (m : y ∈ D.X) (l : W.S j ≤ W.L y) (h : ∀ q ∈ w196408 W v j 𝓗, ∀ z, W.w820043 y (q β) z → W.w820043 y (q β') z)
    (e : v159054 (D' := D) β.1 y = v159054 β'.1 y) : β'.1 = β.1 := by
  have k := (t _ β.2).1
  have k' := (t _ β'.2).1
  obtain ⟨j', l'⟩ := w176341 A (w711136 k m)
  obtain ⟨c, c1, c2⟩ := (A.hk j j' _ _ k).2 y m l l'
  obtain ⟨c', w915672, w905775⟩ := (A.hk j j' _ _ k').2 y m l (e ▸ l')
  obtain ⟨w, w579066, w247127⟩ := w548118 A k m l l'
  have u := (w239801 (j := j) A t V w777486 w754151 reg w043961 j').1
  obtain rfl : c = c' := Matrix.ext fun a b => let ⟨n, o⟩ := (u a b).1; mul_left_cancel₀ (pow_ne_zero n w579066)
    ((h _ o _ ((w247127.pow n).mul (c1 a b))).v584265 (((h _ (w149634 A t V j') _ w247127).pow n).mul (w915672 a b)))
  have i : ∀ a b, (W.c j j' β.1)⁻¹ a b ∈ W.L y := fun a b => let ⟨n, o⟩ := (u a b).2
    w141192 w247127.v509008 (A.w455429 k (A.w096560 j)) le_rfl (A.v308409 w247127 w579066).v509008 ⟨n, A.w359164 m l ((w276729.1 o).2 β)⟩
  have i' : (of fun a b => W.ev y ⟨_, i a b⟩) * c = 1 := Matrix.ext fun a b => mul_apply.trans <| w820043.v584265
    (w799733 m Finset.univ fun r _ => (w464624 m ⟨_, i a r⟩).mul (c1 r b)) (by
    rw [← mul_apply, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 (A.hk j j' _ _ k).1.lie.1), one_apply, one_apply]
    split_ifs; exacts [w328476 m, w558381 m])
  have E : W.E j y * v083616 (β.1⁻¹ * β'.1) = W.E j y := by
    rw [← Matrix.one_mul (W.E j y), ← i', Matrix.mul_assoc _ c, Matrix.mul_assoc, ← c2, Matrix.mul_assoc, ← w728465, ← mul_assoc, w518282 k,
      one_mul, c2, e, w905775]
  obtain ⟨⟨g, o⟩, f, -⟩ := A.fr j y _ (w809121 m l)
  have := (w777486 D).2.2.2 _ _ (w138600 (w991288 k) k') (fun r x n => w141315 (((f g o).1.2.2.1 _).1 ?_ x n)) fun r n => ?_
  · rw [← one_mul β'.1, ← w518282 k, mul_assoc, this, mul_one]
  · rw [show Rat.cast ∘ (_ *ᵥ r) = _ from w704916.P.w101144 (Rat.castHom ℂ) _ r, mulVec_mulVec, Matrix.map_sub _ (map_sub _), Matrix.mul_assoc, Matrix.mul_sub]
    exact (congrArg (fun x => (g * (x - _)) *ᵥ _) E).trans (by simp)
  have c : ∀ r : ℚ, W.w820043 y r r := fun r => by simpa using A.w688498 m r
  rw [← mulVec_mulVec, show β'.1 *ᵥ r = β.1 *ᵥ r from funext fun i => Rat.cast_injective ((c _).v584265 (h (fun β => ((β.1 *ᵥ r) i : ℚ))
    (w276729.2 ⟨fun Ψ β β' ⟨_, _, _, _, _, _, a, b, c, _⟩ => (map_ratCast Ψ _).trans
      (congrArg (fun x : w295602 D.n ℚ => (x i : W.F)) (((w754151 D C _ _ _ _ _ _ (t _ β.2).1 a).2.1 _ _ _ _ b c).2.1 r n).symm), fun β => w708049 (le_sup_right (a := W.S j)
        ⟨_, trivial, map_ratCast _ _⟩)⟩) _ (c _))), mulVec_mulVec, w840396 k, one_mulVec]
theorem v709014 (m : y ∈ D.X) (l : W.S j ≤ W.L y) (h : ∀ q ∈ w196408 W v j 𝓗, ∀ z, W.w820043 y (q β) z → W.w820043 y (q β') z) :
    ∃ γ ∈ D.w499190 3, β'.1 = w277309 γ.1 * β.1 := by
  have n := A.w889826 m l
  have k := fun (β : 𝓗) l => (A.val _ _ (t _ β.2).1 (W.i j) l).2 y m
  have a := (k β (W.i j)).1
  have b := (k β' (W.i j)).1
  obtain ⟨γ, g, e⟩ := ((C.base 3 three_pos dvd_rfl).1.sep _ (w711136 (t _ β.2).1 m) _ (w711136 (t _ β'.2).1 m)).1
    ⟨_, div_ne_zero (pow_ne_zero W.k b) (pow_ne_zero W.k a), funext fun i => by
      have := (h _ (w911621 A t i) _ ((k β i).2 n).1).v584265 ((k β' i).2 n).1
      rw [Pi.smul_apply, smul_eq_mul]; field_simp at this ⊢; linear_combination -this⟩
  exact ⟨γ, g, w892642 (β := ⟨_, w708060 A t β g⟩) A t V w777486 w754151 reg w043961 m l (fun q o z => 
    (w537428 (β' := ⟨_, w708060 A t β g⟩) A t o.1 g rfl).symm ▸ h q o z)
    (by rw [e, ← w149260, ← w354353])⟩
omit A t V w777486 w754151 reg w043961 in
structure w065508 (Q : Subring (𝓗 → W.F)) (μ : ↥(W.S j ⊔ w220534 W.F (w332507 v)) →+* Q) (G : Fin (C.r 3) → Q) : Prop where
  mu : ∀ a β, (μ a).1 β = a
  w368920 : μ.Etale ∧ μ.Finite
  g : ∀ l β, (G l).1 β = W.ζ β l / W.ζ 1 (W.i j)
  sp : Ideal.span (Set.range G) = ⊤
  d : ∀ b, ∀ q ∈ Q, (fun β => W.d j b (q β)) ∈ Q
  h : ∀ j', ∃ m : (fun β => W.h (W.i j) j' β.1) ∈ Q, (∀ a b, (fun β => W.c j j' β.1 a b) ∈ w109143 m ∧ (fun β => (W.c j j' β.1)⁻¹ a b) ∈ w109143 m) ∧
    ∀ a ∈ W.S j', (fun β => W.π β.1 a) ∈ w109143 m
  pr : ∀ I : Ideal Q, I.IsPrime → ∃ β, ∀ q : Q, q.1 β = 0 → q ∈ I
  pt : ∀ y ∈ D.X, W.S j ≤ W.L y → (∀ (q : Q) β, q.1 β ∈ W.L y) ∧ ∀ z : Q →+* ℂ, W.w300491 y (z.comp μ) →
    ∃ β : 𝓗, ∀ β' : 𝓗, (∀ q : Q, W.w820043 y (q.1 β') (z q)) ↔ ∃ γ ∈ D.w499190 3, β'.1 = w277309 γ.1 * β
theorem w150603 (w453864 : w340091) (w994260 : w205751) (pt : v441779) : ∃ Q μ G, w065508 (W := W) (v := v) (j := j) (𝓗 := 𝓗) Q μ G := by
  have := (w199528 A t w777486).fintype
  let μ : ↥(W.S j ⊔ w220534 W.F (w332507 v)) →+* w196408 W v j 𝓗 := ((Pi.constRingHom 𝓗 W.F).comp (Subring.subtype _)).codRestrict _ fun a => w768189 A V a.2
  let pr : w056596 W v 𝓗 → w196408 W v j 𝓗 →+* W.F := fun b => b.1.comp (inclusion inf_le_left)
  have e : ∀ b, (pr b).comp μ = Subring.subtype _ := by rintro ⟨_, β, rfl⟩; rfl
  have i : ∀ q, (∀ b, pr b q = 0) → q = 0 := fun q h => Subtype.ext (_root_.funext fun β => h ⟨_, β, rfl⟩)
  have w912599 : ∀ b q, pr b q ∈ W.w473227 (W.S j ⊔ w220534 W.F ⊤) := by rintro ⟨_, β, rfl⟩ q; exact (w276729.1 q.2).2 β
  have c : ∀ q n, (v879687 (pr · q)).coeff n ∈ W.S j ⊔ w220534 W.F (w332507 v) := fun q n => v467982 A V reg (w203819 (w912599 · q) n) fun σ y y' u Ψ a b g => by
    suffices h : ∀ b : w056596 W v 𝓗, Ψ.toRingHom.comp b.1 ∈ w056596 W v 𝓗 from w877399 (f := Ψ.toRingHom) (φ := fun b => ⟨_, h b⟩)
      (fun _ _ e => Subtype.ext (RingHom.ext fun q => Ψ.injective (RingHom.congr_fun (congrArg Subtype.val e) q))) (fun _ => by rfl) n
    rintro ⟨_, β, rfl⟩
    obtain ⟨x, w, m, -⟩ := w178232 b three_pos dvd_rfl (w711136 (t _ β.2).1 (C.wf _ _ _ _ b).1)
    obtain ⟨β', -, k, rfl⟩ := (w754151 D C _ _ _ _ _ _ (t _ β.2).1 b).1 _ _ m
    have o : w737117 W v Ψ β β' := ⟨_, _, _, _, _, a, b, m, k, g⟩
    exact ⟨⟨β', w656369 t o⟩, RingHom.ext fun q => (q.2 Ψ β ⟨β', _⟩ o).symm⟩
  have dt : ∀ a b, W.d j a ((W.P j).t b) = if a = b then 1 else 0 := fun a b => by
    rw [← (A.w368920 j).2.2.2.1, ((A.w368920 j).2.1.dt a b).1]; split_ifs <;> rfl
  have w614456 : ∀ b, ∀ a ∈ v027078 W v, W.d j b a = 0 := fun b a m => w680711 (w701634 _) (w046036 m)
  have e0 := w903109 w453864 (v027078 W v) (A.w368920 j).1 dt w614456
  have w368920 := w994260 _ _ _ _ μ pr _ _ _ _ (v027078 W v) _ e0 dt w614456 e i (fun b q => ⟨⟨_, w361833 A V reg b q.2⟩, by rintro ⟨_, β, rfl⟩; rfl⟩)
    fun q => (v185148 e i c q).imp fun _ h => h.1
  have w022064 : ∀ y (z : w196408 W v j 𝓗 →+* ℂ), W.w300491 y (z.comp μ) → ∃ β, ∀ q, W.w820043 y (q.1 β) (z q) := fun y z h => by
    obtain ⟨⟨_, β, rfl⟩, k⟩ := v485831 e i c h.le (fun b q => A.w359164 h.v509008 (le_sup_left.trans h.le) (w912599 b q)) (W.ev y) z (h.v584265 (w809121 h.v509008 _))
    exact ⟨β, fun q => ⟨h.v509008, _, (k q).symm⟩⟩
  refine ⟨_, μ, fun l => ⟨_, w911621 A t l⟩, fun _ _ => rfl, w368920, fun _ _ => rfl, by_contra fun n => ?_, fun b _ => w361833 A V reg b,
    fun j' => ⟨_, w239801 A t V w777486 w754151 reg w043961 j'⟩, fun I h => let ⟨⟨_, β, rfl⟩, k⟩ := v418731 i I h; ⟨β, k⟩,
    fun y m l => ⟨fun q β => A.w359164 m l ((w276729.1 q.2).2 β), fun z h => let ⟨β, k⟩ := w022064 y z h; ⟨β, fun β' => ⟨fun k' =>
      v709014 A t V w777486 w754151 reg w043961 m l fun q o w f => (k ⟨q, o⟩).v584265 f ▸ k' ⟨q, o⟩, fun ⟨γ, g, f⟩ q => (w537428 A t q.2.1 g f).symm ▸ k q⟩⟩⟩⟩
  have w429742 : ∀ y ∈ D.X, w220534 W.F (w332507 v) ≤ W.L y := fun y m => w647731 fun c _ => (A.w688498 m c).v509008
  obtain ⟨x, m, -⟩ := A.den ∅
  obtain ⟨z, a, b⟩ := null (k := v027078 W v) (f := μ.comp (inclusion le_sup_right)) (w368920.2.finiteType.comp (by
    have := (w849877 e0).comp (RingHom.finiteType_algebraMap.2 (inferInstance : Algebra.FiniteType (v027078 W v).toSubring _))
    rwa [algebraMap_eq, eval₂Hom_comp_C] at this)) ((W.ev x).comp (inclusion (w429742 x m))) n
  have a' : ∀ y ∈ D.X, W.w300491 y ((z.comp μ).comp (inclusion le_sup_right)) := by
    rintro y o ⟨_, c, r, rfl⟩
    exact ((A.w688498 m c).2.2.symm.trans (RingHom.congr_fun a ⟨_, c, r, rfl⟩).symm) ▸ A.w688498 o c
  obtain ⟨y, o⟩ := ((pt _ _ _ _ W _ H N A j).2.1 ((z.comp μ).comp (inclusion le_sup_left))).1.2 fun ⟨_, _⟩ r f => by
    obtain ⟨c, g, -, g'⟩ := A.w927159 r
    subst f
    exact (a' x m ⟨_, c, w992670.2 fun σ h => w537917 A V h c.1 (g ▸ (r : K).2), g'.symm⟩).v584265 (A.w289787 m r)
  obtain ⟨β, k⟩ := w022064 y z (o.v479243 (a' y o.v509008))
  refine (C.base 3 three_pos dvd_rfl).1.model.ne _ (w711136 (t _ β.2).1 o.v509008) (_root_.funext fun l => ?_)
  obtain ⟨f, g⟩ := (A.val _ _ (t _ β.2).1 (W.i j) l).2 y o.v509008
  have n := A.w889826 o.v509008 o.le
  exact (div_eq_zero_iff.1 (((g n).1.v584265 (k ⟨_, w911621 A t l⟩)).trans (b _ (Ideal.subset_span ⟨l, rfl⟩)))).resolve_right
    (mul_ne_zero (pow_ne_zero _ f) n)
omit A t V
theorem w317680 (w453864 : w340091) (w994260 : w205751) (pt : v441779) : w931492 := fun _ _ _ _ W _ _ _ A _ _ _ V j _ 𝓗 t => by
  obtain ⟨Q, μ, G, h⟩ := w150603 (j := j) A t V w777486 w754151 reg w043961 w453864 w994260 pt
  refine ⟨Q, μ, G, h.mu, h.w368920.1, h.w368920.2, h.g, h.sp, fun j' => ?_, h.pr, h.pt⟩
  obtain ⟨m, k, -⟩ := h.h j'
  obtain ⟨n, o⟩ := w900945 (a := fun x : Bool × _ × _ => fun β : 𝓗 => (bif x.1 then W.c j j' β else (W.c j j' β)⁻¹) x.2.1 x.2.2) (fun _ => m)
    fun | (true, a, b) => (k a b).1 | (false, a, b) => (k a b).2
  exact ⟨n, of fun a b => ⟨_, o (true, a, b)⟩, of fun a b => ⟨_, o (false, a, b)⟩, fun _ _ _ => ⟨rfl, rfl⟩⟩

end w581521.w167885.w928675
