import P.M94713
import P.M18453
set_option autoImplicit false

theorem w675311.w708403 : w675311.w962625 := by
  intro N K L _ _ _ I
  refine ⟨le_antisymm (fun _ h => w675311.w800264.v105279 h) Ideal.le_comap_map, le_antisymm (fun g h => w675311.w800264.v037707 fun p l => ?_) (Ideal.map_le_iff_le_comap.2 fun f h l => ?_),
    fun ι κ _ M g p h => ⟨fun i => w675311.w800264.v424999 p (g i), fun i => w675311.w800264.co p (g i), fun j => ?_⟩⟩
  · obtain ⟨e, m⟩ := h l
    refine ⟨e, ?_⟩
    rw [← w675311.w800264.v665522, w675311.w800264.w857491]
    exact w675311.w800264.v509008 p m
  · obtain ⟨e, m⟩ := h l
    refine ⟨e, ?_⟩
    rw [← w675311.w800264.w857491 (K := K), ← map_mul]
    exact Ideal.mem_map_of_mem _ m
  · simpa only [w675311.w800264.w592866, w675311.w800264.v665522] using w675311.w800264.v509008 p (h j)
