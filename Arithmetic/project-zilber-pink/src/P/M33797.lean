import P.M10075
import P.M09907
import P.M06471
import P.M84176

set_option autoImplicit false
noncomputable section
namespace w581521.w260135.w062698
open Matrix w581521.L w581521.LT.A.K w581521.w248003.w971503
open Algebra (adjoin)
open W (w922546 w582664 G)
open w209888.R (w121806 w451526 w190160)

section
variable {n : ℕ} {L : w148367 n} {J : w295602 n ℝ} (w513829 : J ∈ w715738 L) {S H Z : w943200 n ℂ} {a b z : w295602 n ℂ}
include w513829
theorem snd (s : w922546 L S) : ∀ x ∈ S, (∀ y ∈ S, w496529 L x y = 0) → x = 0 := fun x m h =>
  have := s.w825663
  congrArg Subtype.val (v253188 (F := ℂ) (L := w582664 s.1) (M := G L ℂ) (x := ⟨x, m⟩)
    (fun _ k => Subtype.ext (w128633 w513829 (mulVec_injective (funext fun v => (k v).trans (zero_mulVec v).symm)))) fun y =>
    (LieModule.traceForm_apply_apply ..).trans ((congrArg (LinearMap.trace ℂ (w295602 n ℂ)) (LinearMap.ext fun v =>
      mulVec_mulVec v (ad L ℂ x) (ad L ℂ y.1))).trans ((trace_toLin'_eq _).trans ((w891079 x y.1).symm.trans (h _ y.2)))))
variable (d : v593690 (ad L ℂ a)) (w845128 : a ∈ H) (w382937 : ∀ b ∈ H, (spectrum ℂ (ad L ℂ b)).ncard ≤ (spectrum ℂ (ad L ℂ a)).ncard)
include d w845128 w382937
theorem w094945 (s : w922546 L S) (l : S ≤ H) (h : Lie.Sub L H) (N : ∀ y ∈ S, ad L ℂ a *ᵥ y ∈ S) (m : b ∈ S) (k : ad L ℂ a *ᵥ b = 0) :
    ad L ℂ b ∈ adjoin ℂ {ad L ℂ a} := by
  obtain ⟨t, ⟨-, t1⟩, t2, w823203⟩ := w776193 w513829 (I := ⊤) (fun _ _ _ => trivial) d le_top w845128 w382937 (h a w845128) b (Submodule.mem_sup_left (l m)) k
  replace t1 : ad L ℂ t ∈ adjoin ℂ {ad L ℂ a} := t1
  obtain ⟨u, u1, w780697⟩ := v989340 (z := b - t) s.1 (snd w513829 s) fun w q => by
    rw [w550753, sub_mulVec]; exact sub_mem (s.1 b m w q) (w006465 t1 N w q)
  obtain rfl := snd w513829 s u u1 fun w q => by
    have := (w780697 w q).1
    rwa [map_sub, LinearMap.sub_apply, w405808, w823203 w (Submodule.mem_sup_left (l q)), zero_sub, neg_eq_zero] at this
  rw [sub_zero] at w780697
  rwa [sub_eq_zero.1 (w490907 w513829 (x := b - t) fun y => ?_)]
  obtain ⟨v, v1, v2⟩ := s.w637188 (P := ⊤) (Q := LinearMap.ker (w496529 L (b - t))) le_top (fun x q w _ => neg_eq_zero.1 (by
    rw [← w090977, w820623 (w780697 x q).2, map_zero, LinearMap.zero_apply])) (m := y) trivial
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at v2
  refine v2.trans (w309379 (W := w915899 L S) d (fun y q => w459168.2 fun x r => ?_) (by
    rw [mulVec_sub, k, w820623 (w063307 w513829 t1 (w567354 a)), sub_self]) (fun y q r => (w405808 _ _).trans (w999931 (w820623 (by
      rw [w550753, sub_mulVec, w459168.1 q b m, w063307 w513829 t1 r, sub_self])) t2)) v (w459168.2 v1))
  have := w459168.1 q _ (N x r)
  rwa [w343292, sub_mulVec, ← mulVec_mulVec, w459168.1 q x r, mulVec_zero, zero_sub, neg_eq_zero, ← mulVec_mulVec] at this
theorem v930430 (c : ∀ x ∈ Z, ad L ℂ a *ᵥ x = 0 ∧ ∀ y ∈ Z, ad L ℂ x *ᵥ y = 0) (m : z ∈ Z) (w833574 : v593690 (ad L ℂ z))
    (h : ∀ (w w' : w295602 n ℂ) (ω ω' : w295602 n ℂ →ₗ[ℂ] ℂ), w ≠ 0 → w' ≠ 0 → (∀ x ∈ Z, ad L ℂ x *ᵥ w = ω x • w) →
      (∀ x ∈ Z, ad L ℂ x *ᵥ w' = ω' x • w') → (∀ x ∈ Z ⊓ H, ω x = ω' x) → ω z = ω' z) : ad L ℂ z ∈ adjoin ℂ {ad L ℂ a} := by
  have t : ∀ (μ ν : ℂ) v, v ≠ 0 → ad L ℂ a *ᵥ v = μ • v → ad L ℂ z *ᵥ v = ν • v → ∃ w, ∃ ω : w295602 n ℂ →ₗ[ℂ] ℂ, w ≠ 0 ∧
      ad L ℂ a *ᵥ w = μ • w ∧ ω z = ν ∧ ∀ x ∈ Z, ad L ℂ x *ᵥ w = ω x • w := fun μ ν v o p q => by
    obtain ⟨w, ⟨w247127, w187560⟩, w579066, w850106⟩ := w967247 (𝒜 := ad L ℂ '' Z) (by rintro _ ⟨x, r, rfl⟩ _ ⟨y, s, rfl⟩; exact w244791 ((c x r).2 y s))
      ((ad L ℂ a).mulVecLin.eqLocus (LinearMap.lsmul ℂ _ μ) ⊓ (ad L ℂ z).mulVecLin.eqLocus (LinearMap.lsmul ℂ _ ν))
      ((Submodule.ne_bot_iff _).2 ⟨v, ⟨p, q⟩, o⟩) (by
        rintro _ ⟨x, r, rfl⟩ y ⟨s, s'⟩
        exact ⟨(w690420 (w244791 (c x r).1) y).trans ((congrArg _ s).trans (mulVec_smul ..)),
          (w690420 (w244791 ((c z m).2 x r)) y).trans ((congrArg _ s').trans (mulVec_smul ..))⟩)
    obtain ⟨i, w392929⟩ := Function.ne_iff.1 w579066
    have e : ∀ x (μ : ℂ), ad L ℂ x *ᵥ w = μ • w → ((w i)⁻¹ • LinearMap.proj i ∘ₗ (w760178 L).flip w) x = μ := fun x μ r =>
      (congrArg ((w i)⁻¹ * · i) r).trans ((congrArg ((w i)⁻¹ * ·) (mul_comm μ (w i))).trans (inv_mul_cancel_left₀ w392929 μ))
    exact ⟨w, _, w579066, w247127, e z ν w187560, fun x r => (w850106 _ ⟨x, r, rfl⟩).elim fun μ s => (e x μ s).symm ▸ s⟩
  have : ∀ μ : ℂ, ∃ ν' : ℂ, ∀ (ν : ℂ) v, v ≠ 0 → ad L ℂ a *ᵥ v = μ • v → ad L ℂ z *ᵥ v = ν • v → ν = ν' := fun μ => by
    by_cases k : ∃ (ν : ℂ) (v : _), v ≠ 0 ∧ ad L ℂ a *ᵥ v = μ • v ∧ ad L ℂ z *ᵥ v = ν • v
    swap
    · exact ⟨0, fun ν v o p q => (k ⟨ν, v, o, p, q⟩).elim⟩
    obtain ⟨ν', v', o', p', q'⟩ := k
    refine ⟨ν', fun ν v o p q => ?_⟩
    obtain ⟨w, ω, w579066, w247127, rfl, w187560⟩ := t μ ν v o p q
    obtain ⟨w', ω', w565384, w570230, rfl, w693508⟩ := t μ ν' v' o' p' q'
    refine h w w' ω ω' w579066 w565384 w187560 w693508 fun x r => ?_
    obtain ⟨s, ⟨-, s1⟩, s2⟩ := v537254 w513829 (I := ⊤) (fun _ _ _ => trivial) d le_top w845128 w382937 r.2 (c x r.1).1
    obtain ⟨ψ, f⟩ := w804949 (show ad L ℂ s ∈ adjoin ℂ {ad L ℂ a} from s1)
    have e : ∀ w (ν : ℂ), w ≠ 0 → ad L ℂ a *ᵥ w = μ • w → ad L ℂ x *ᵥ w = ν • w → ν = ψ μ := fun w ν o p q => by
      have : ad L ℂ (x - s) *ᵥ w = (ν - ψ μ) • w := by rw [w550753, sub_mulVec, q, f μ w p, sub_smul]
      exact sub_eq_zero.1 ((smul_eq_zero.1 (this.symm.trans (w111640 s2 this))).resolve_right o)
    exact (e w _ w579066 w247127 (w187560 x r.1)).trans (e w' _ w565384 w570230 (w693508 x r.1)).symm
  choose ψ f using this
  obtain ⟨M, p, q⟩ := w732004 (ad L ℂ a) ψ
  rwa [sub_eq_zero.1 (w920222 (M := ad L ℂ z - M) d w833574 (w244791 (c z m).1).symm fun μ ν v r s => ?_)]
  obtain rfl | o := eq_or_ne v 0
  · exact mulVec_zero _
  · rw [sub_mulVec, s, q μ v r, f μ ν v o r s, sub_self]
end
theorem w194421 {D : w063846} {y} {V 𝔰 : w943200 D.n ℂ} {a c} (hu : w840135 y V) (w582664 : Lie.Sub D.L V) (e : 𝔰 = v015092 (D.w107538 (D.v804134 y)) ⊓ (V ⊔ v015092 (w476996 y)))
    (k : w322339 D.L 𝔰) (l : 𝔰 ≤ V) (m : D.v804134 y = w476996 y ⊔ D.w107538 (D.v804134 y)) (z : v015092 (w476996 y) ≤ Submodule.span ℂ {z ∈ v015092 (w476996 y) | w873665 c (ad D.L ℂ z)})
    (w845128 : a ∈ V) (d : v593690 (ad D.L ℂ a)) (w382937 : ∀ b ∈ V, (spectrum ℂ (ad D.L ℂ b)).ncard ≤ (spectrum ℂ (ad D.L ℂ a)).ncard) :
    ∃ 𝔱 ≤ 𝔰, (∀ x ∈ 𝔰, w697109 D.L x 𝔱 → x ∈ 𝔱) ∧ ∀ s ∈ 𝔱 ⊔ v015092 (w476996 y), ad D.L ℂ s ∈ adjoin ℂ {ad D.L ℂ a} := by
  have c : ∀ x ∈ v015092 (D.v804134 y), ∀ w ∈ v015092 (w476996 y), ad D.L ℂ x *ᵥ w = 0 := fun x p w q => (w121806 (S := ⊥)).2
    (fun _ r => (congrArg _ ((Submodule.mem_bot ℚ).1 r)).trans (map_zero _)) (w190160 (V := D.v804134 y) (W := w476996 y) (W' := ⊥) (fun x p w q => w860166.1 q.2 x p) x p w q)
  have w954871 : v015092 (w476996 y) ≤ v015092 (D.v804134 y) := w121806.2 fun _ r => w451526 r.1
  obtain ⟨w, w247127, s, s1, rfl⟩ := Submodule.mem_sup.1 ((w121806 (S := v015092 (w476996 y) ⊔ v015092 (D.w107538 (D.v804134 y)))).2 (fun x p => by
    obtain ⟨w, w247127, s, s1, rfl⟩ := Submodule.mem_sup.1 (m.le p)
    exact map_add (LT.w512442 D.n) w s ▸ Submodule.add_mem_sup (w451526 w247127) (w451526 s1)) (hu.1 w845128))
  have s2 : s ∈ 𝔰 := e.ge ⟨s1, add_sub_cancel_left w s ▸ sub_mem (Submodule.mem_sup_left w845128) (Submodule.mem_sup_right w247127)⟩
  have r : ∀ x ∈ 𝔰, ad D.L ℂ (w + s) *ᵥ x = ad D.L ℂ s *ᵥ x := fun x p => by
    rw [w512220, add_mulVec, w820623 (c x (hu.1 (l p)) w w247127), zero_add]
  refine ⟨𝔰 ⊓ LinearMap.ker (ad D.L ℂ (w + s)).mulVecLin, inf_le_left, fun x p q => ⟨p, (r x p).trans (w820623 (q s ⟨s2,
    (r s s2).trans (w567354 s)⟩))⟩, fun _ p => sup_le (c := (adjoin ℂ {ad D.L ℂ (w + s)}).toSubmodule.comap (w447472 D.L ℂ)) (fun b p =>
      w094945 D.mem d w845128 w382937 (W.w567578 k) l w582664 (fun x q => (r x q).symm ▸ k.1 s s2 x q) p.1 p.2) (z.trans (Submodule.span_le.2 fun b p =>
        v930430 D.mem d w845128 w382937 (fun x q => ⟨c _ (hu.1 w845128) x q, c x (w954871 q)⟩) p.1 (w210344 (w687922 p.2)) fun v v' ω ω' o o' f f' g => ?_)) p⟩
  have := hu.2 2 ![1, -1] ![v, v'] ![ω, ω'] (Fin.forall_fin_two.2 ⟨⟨o, f⟩, o', f'⟩) (fun x q => by
    obtain ⟨u, u1, t, t1, rfl⟩ := Submodule.mem_sup.1 q.2
    simp [-map_add, g _ ⟨q.1, add_mem u1 (l (e.ge ⟨t1, add_sub_cancel_left u t ▸ sub_mem (Submodule.mem_sup_right q.1)
      (Submodule.mem_sup_left u1)⟩))⟩]) b p.1
  simpa [add_neg_eq_zero] using this

end w581521.w260135.w062698
