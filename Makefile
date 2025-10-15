# TLA+ Formal Verification Makefile
# Uses TLA+ tools directly without requiring aliases

# Directories
SPEC_DIR := specs
BUILD_DIR := build
CERT_DIR := $(SPEC_DIR)/certificates
ROTOR_DIR := $(SPEC_DIR)/rotor
VOTOR_DIR := $(SPEC_DIR)/votor
TIMEOUT_DIR := $(SPEC_DIR)/timeout
LEADER_DIR := $(SPEC_DIR)/leader_rotation
SAFETY_DIR := $(SPEC_DIR)/safety
LIVENESS_DIR := $(SPEC_DIR)/liveness
POOL_DIR := $(SPEC_DIR)/pool
BLOKSTOR_DIR := $(SPEC_DIR)/blokstor
REPAIR_DIR := $(SPEC_DIR)/repair
RESILIENCE_DIR := $(SPEC_DIR)/resilience
SAMPLING_DIR := $(SPEC_DIR)/sampling
PARTITION_DIR := $(SPEC_DIR)/partition
GST_DIR := $(SPEC_DIR)/gst
INTEGRATION_DIR := $(SPEC_DIR)/integration
TIMEOUTS_DIR := $(SPEC_DIR)/timeouts

# Output directories
CERT_OUT := $(BUILD_DIR)/certificates
ROTOR_OUT := $(BUILD_DIR)/rotor
VOTOR_OUT := $(BUILD_DIR)/votor
TIMEOUT_OUT := $(BUILD_DIR)/timeout
LEADER_OUT := $(BUILD_DIR)/leader_rotation
SAFETY_OUT := $(BUILD_DIR)/safety
LIVENESS_OUT := $(BUILD_DIR)/liveness
POOL_OUT := $(BUILD_DIR)/pool
BLOKSTOR_OUT := $(BUILD_DIR)/blokstor
REPAIR_OUT := $(BUILD_DIR)/repair
RESILIENCE_OUT := $(BUILD_DIR)/resilience
SAMPLING_OUT := $(BUILD_DIR)/sampling
PARTITION_OUT := $(BUILD_DIR)/partition
GST_OUT := $(BUILD_DIR)/gst
INTEGRATION_OUT := $(BUILD_DIR)/integration
TIMEOUTS_OUT := $(BUILD_DIR)/timeouts
MASTER_OUT := $(BUILD_DIR)/master

# TLA+ tools (update path if tla2tools.jar is elsewhere)
TLA_TOOLS := ~/tla2tools.jar
TLC := java -Xmx8g -cp $(TLA_TOOLS) tlc2.TLC
SANY := java -Xmx8g -cp $(TLA_TOOLS) tla2sany.SANY

# TLA+ files
CERT_TLA := $(CERT_DIR)/cert.tla
CERT_CFG := $(CERT_DIR)/cert.cfg
ROTOR_TLA := $(ROTOR_DIR)/rotor.tla
ROTOR_CFG := $(ROTOR_DIR)/rotor.cfg
VOTOR_TLA := $(VOTOR_DIR)/votor.tla
VOTOR_CFG := $(VOTOR_DIR)/votor.cfg
TIMEOUT_TLA := $(TIMEOUT_DIR)/timeout_skip.tla
TIMEOUT_CFG := $(TIMEOUT_DIR)/timeout_skip.cfg
LEADER_TLA := $(LEADER_DIR)/leader_rotation.tla
LEADER_CFG := $(LEADER_DIR)/leader_rotation.cfg
SAFETY_TLA := $(SAFETY_DIR)/safety.tla
SAFETY_CFG := $(SAFETY_DIR)/safety.cfg
SAFETY_LEMMAS_TLA := $(SAFETY_DIR)/safety_lemmas.tla
SAFETY_LEMMAS_CFG := $(SAFETY_DIR)/safety_lemmas.cfg
PROGRESS_TLA := $(LIVENESS_DIR)/progress_partial_sync.tla
PROGRESS_CFG := $(LIVENESS_DIR)/progress_partial_sync.cfg
FASTPATH_TLA := $(LIVENESS_DIR)/fast_path_completion.tla
FASTPATH_CFG := $(LIVENESS_DIR)/fast_path_completion.cfg
BOUNDED_TLA := $(LIVENESS_DIR)/bounded_finalization.tla
BOUNDED_CFG := $(LIVENESS_DIR)/bounded_finalization.cfg
LIVENESS_LEMMAS_TLA := $(LIVENESS_DIR)/liveness_lemmas.tla
LIVENESS_LEMMAS_CFG := $(LIVENESS_DIR)/liveness_lemmas.cfg
POOL_TLA := $(POOL_DIR)/pool.tla
POOL_CFG := $(POOL_DIR)/pool.cfg
BLOKSTOR_TLA := $(BLOKSTOR_DIR)/blokstor.tla
BLOKSTOR_CFG := $(BLOKSTOR_DIR)/blokstor.cfg
REPAIR_TLA := $(REPAIR_DIR)/repair.tla
REPAIR_CFG := $(REPAIR_DIR)/repair.cfg
RESILIENCE_TLA := $(RESILIENCE_DIR)/resilience.tla
RESILIENCE_CFG := $(RESILIENCE_DIR)/resilience.cfg
PS_P_TLA := $(SAMPLING_DIR)/ps_p_sampling.tla
PS_P_CFG := $(SAMPLING_DIR)/ps_p_sampling.cfg
PARTITION_TLA := $(PARTITION_DIR)/partition_recovery.tla
GST_TLA := $(GST_DIR)/full_gst_model.tla
EVENT_FLOW_TLA := $(INTEGRATION_DIR)/event_flow.tla
MASTER_TEST_CFG := $(INTEGRATION_DIR)/master_test.cfg
DYNAMIC_TIMEOUTS_TLA := $(TIMEOUTS_DIR)/dynamic_timeouts.tla
ALPENGLOW_MASTER_TLA := $(SPEC_DIR)/alpenglow_master.tla

# TLC flags
TLC_FLAGS := -workers auto -cleanup
TLC_DEADLOCK := -deadlock

.PHONY: all help clean certificates rotor votor timeout leader safety safety-lemmas liveness progress fastpath bounded \
        pool blokstor repair resilience sampling partition gst integration master integration-test master-test \
        dynamic-timeouts syntax-check safety-all liveness-all master-all
.DEFAULT_GOAL := help

## help: Show this help message
help:
	@echo "TLA+ Formal Verification Commands"
	@echo "================================="
	@echo ""
	@sed -n 's/^##//p' $(MAKEFILE_LIST) | column -t -s ':' | sed -e 's/^/ /'
	@echo ""

## all: Run all verifications (safety + liveness)
all: certificates rotor votor timeout leader safety liveness pool blokstor repair resilience sampling partition gst integration master

## safety-all: Run all safety property verifications
safety-all: certificates rotor votor timeout leader safety safety-lemmas resilience blokstor pool

## liveness-all: Run all liveness property verifications  
liveness-all: progress fastpath bounded liveness-lemmas dynamic-timeouts

## master-all: Run all integrated protocol verifications
master-all: integration master master-test integration-test

## syntax-check: Check syntax of all TLA+ files
syntax-check: syntax-cert syntax-rotor syntax-votor syntax-timeout syntax-leader syntax-safety syntax-progress \
              syntax-pool syntax-blokstor syntax-repair syntax-resilience syntax-sampling syntax-partition \
              syntax-gst syntax-integration syntax-master syntax-timeouts

syntax-cert:
	@echo "Checking syntax: $(CERT_TLA)"
	@cd $(CERT_DIR) && $(SANY) cert.tla

syntax-rotor:
	@echo "Checking syntax: $(ROTOR_TLA)"
	@cd $(ROTOR_DIR) && $(SANY) rotor.tla

syntax-votor:
	@echo "Checking syntax: $(VOTOR_TLA)"
	@cd $(VOTOR_DIR) && $(SANY) votor.tla

syntax-timeout:
	@echo "Checking syntax: $(TIMEOUT_TLA)"
	@cd $(TIMEOUT_DIR) && $(SANY) timeout_skip.tla

syntax-leader:
	@echo "Checking syntax: $(LEADER_TLA)"
	@cd $(LEADER_DIR) && $(SANY) leader_rotation.tla

syntax-safety:
	@echo "Checking syntax: $(SAFETY_TLA)"
	@cd $(SAFETY_DIR) && $(SANY) safety.tla
	@cd $(SAFETY_DIR) && $(SANY) safety_lemmas.tla

syntax-progress:
	@echo "Checking syntax: $(PROGRESS_TLA)"
	@cd $(LIVENESS_DIR) && $(SANY) progress_partial_sync.tla
	@cd $(LIVENESS_DIR) && $(SANY) fast_path_completion.tla
	@cd $(LIVENESS_DIR) && $(SANY) bounded_finalization.tla
	@cd $(LIVENESS_DIR) && $(SANY) liveness_lemmas.tla

syntax-pool:
	@echo "Checking syntax: $(POOL_TLA)"
	@cd $(POOL_DIR) && $(SANY) pool.tla

syntax-blokstor:
	@echo "Checking syntax: $(BLOKSTOR_TLA)"
	@cd $(BLOKSTOR_DIR) && $(SANY) blokstor.tla

syntax-repair:
	@echo "Checking syntax: $(REPAIR_TLA)"
	@cd $(REPAIR_DIR) && $(SANY) repair.tla

syntax-resilience:
	@echo "Checking syntax: $(RESILIENCE_TLA)"
	@cd $(RESILIENCE_DIR) && $(SANY) resilience.tla

syntax-sampling:
	@echo "Checking syntax: $(PS_P_TLA)"
	@cd $(SAMPLING_DIR) && $(SANY) ps_p_sampling.tla

syntax-partition:
	@echo "Checking syntax: $(PARTITION_TLA)"
	@cd $(PARTITION_DIR) && $(SANY) partition_recovery.tla

syntax-gst:
	@echo "Checking syntax: $(GST_TLA)"
	@cd $(GST_DIR) && $(SANY) full_gst_model.tla

syntax-integration:
	@echo "Checking syntax: $(EVENT_FLOW_TLA)"
	@cd $(INTEGRATION_DIR) && $(SANY) event_flow.tla

syntax-master:
	@echo "Checking syntax: $(ALPENGLOW_MASTER_TLA)"
	@cd $(SPEC_DIR) && $(SANY) alpenglow_master.tla

syntax-timeouts:
	@echo "Checking syntax: $(DYNAMIC_TIMEOUTS_TLA)"
	@cd $(TIMEOUTS_DIR) && $(SANY) dynamic_timeouts.tla

## certificates: Verify certificate consensus protocol
certificates: $(CERT_OUT)
	@echo "Running TLC model checker on certificates..."
	@mkdir -p $(CERT_OUT)
	@cd $(CERT_DIR) && $(TLC) $(TLC_FLAGS) -config cert.cfg cert.tla -metadir ../../$(CERT_OUT)
	@echo "✓ Certificate verification complete"

## rotor: Verify rotor shred distribution protocol  
rotor: $(ROTOR_OUT)
	@echo "Running TLC model checker on rotor..."
	@mkdir -p $(ROTOR_OUT)
	@cd $(ROTOR_DIR) && $(TLC) $(TLC_FLAGS) -config rotor.cfg rotor.tla -metadir ../../$(ROTOR_OUT)
	@echo "✓ Rotor verification complete"

## votor: Verify votor dual-path voting protocol
votor: $(VOTOR_OUT)
	@echo "Running TLC model checker on votor..."
	@mkdir -p $(VOTOR_OUT)
	@cd $(VOTOR_DIR) && $(TLC) $(TLC_FLAGS) -config votor.cfg votor.tla -metadir ../../$(VOTOR_OUT)
	@echo "✓ Votor verification complete"

## timeout: Verify timeout mechanisms and skip certificate logic
timeout: $(TIMEOUT_OUT)
	@echo "Running TLC model checker on timeout..."
	@mkdir -p $(TIMEOUT_OUT)
	@cd $(TIMEOUT_DIR) && $(TLC) $(TLC_FLAGS) -config timeout_skip.cfg timeout_skip.tla -metadir ../../$(TIMEOUT_OUT)
	@echo "✓ Timeout verification complete"

## leader: Verify leader rotation and window management
leader: $(LEADER_OUT)
	@echo "Running TLC model checker on leader rotation..."
	@mkdir -p $(LEADER_OUT)
	@cd $(LEADER_DIR) && $(TLC) $(TLC_FLAGS) -config leader_rotation.cfg leader_rotation.tla -metadir ../../$(LEADER_OUT)
	@echo "✓ Leader rotation verification complete"

## safety: Verify safety properties
safety: $(SAFETY_OUT)
	@echo "Running TLC model checker on safety properties..."
	@mkdir -p $(SAFETY_OUT)
	@cd $(SAFETY_DIR) && $(TLC) $(TLC_FLAGS) -config safety.cfg safety.tla -metadir ../../$(SAFETY_OUT)
	@echo "✓ Safety verification complete"

## safety-lemmas: Verify safety lemmas
safety-lemmas: $(SAFETY_OUT)
	@echo "Running TLC model checker on safety lemmas..."
	@mkdir -p $(SAFETY_OUT)
	@cd $(SAFETY_DIR) && $(TLC) $(TLC_FLAGS) -config safety_lemmas.cfg safety_lemmas.tla -metadir ../../$(SAFETY_OUT)
	@echo "✓ Safety lemmas verification complete"

## progress: Verify progress under partial synchrony (liveness)
progress: $(LIVENESS_OUT)
	@echo "Running TLC model checker on progress/liveness properties..."
	@mkdir -p $(LIVENESS_OUT)
	@cd $(LIVENESS_DIR) && $(TLC) $(TLC_FLAGS) -config progress_partial_sync.cfg progress_partial_sync.tla -metadir ../../$(LIVENESS_OUT)
	@echo "✓ Progress liveness verification complete"

## fastpath: Verify fast path completion
fastpath: $(LIVENESS_OUT)
	@echo "Running TLC model checker on fast path completion..."
	@mkdir -p $(LIVENESS_OUT)
	@cd $(LIVENESS_DIR) && $(TLC) $(TLC_FLAGS) -config fast_path_completion.cfg fast_path_completion.tla -metadir ../../$(LIVENESS_OUT)
	@echo "✓ Fast path completion verification complete"

## bounded: Verify bounded finalization time
bounded: $(LIVENESS_OUT)
	@echo "Running TLC model checker on bounded finalization..."
	@mkdir -p $(LIVENESS_OUT)
	@cd $(LIVENESS_DIR) && $(TLC) $(TLC_FLAGS) -config bounded_finalization.cfg bounded_finalization.tla -metadir ../../$(LIVENESS_OUT)
	@echo "✓ Bounded finalization verification complete"

## liveness-lemmas: Verify liveness lemmas
liveness-lemmas: $(LIVENESS_OUT)
	@echo "Running TLC model checker on liveness lemmas..."
	@mkdir -p $(LIVENESS_OUT)
	@cd $(LIVENESS_DIR) && $(TLC) $(TLC_FLAGS) -config liveness_lemmas.cfg liveness_lemmas.tla -metadir ../../$(LIVENESS_OUT)
	@echo "✓ Liveness lemmas verification complete"

## pool: Verify vote and certificate pool
pool: $(POOL_OUT)
	@echo "Running TLC model checker on pool..."
	@mkdir -p $(POOL_OUT)
	@cd $(POOL_DIR) && $(TLC) $(TLC_FLAGS) -config pool.cfg pool.tla -metadir ../../$(POOL_OUT)
	@echo "✓ Pool verification complete"

## blokstor: Verify block storage
blokstor: $(BLOKSTOR_OUT)
	@echo "Running TLC model checker on blokstor..."
	@mkdir -p $(BLOKSTOR_OUT)
	@cd $(BLOKSTOR_DIR) && $(TLC) $(TLC_FLAGS) -config blokstor.cfg blokstor.tla -metadir ../../$(BLOKSTOR_OUT)
	@echo "✓ Blokstor verification complete"

## repair: Verify block repair protocol
repair: $(REPAIR_OUT)
	@echo "Running TLC model checker on repair..."
	@mkdir -p $(REPAIR_OUT)
	@cd $(REPAIR_DIR) && $(TLC) $(TLC_FLAGS) -config repair.cfg repair.tla -metadir ../../$(REPAIR_OUT)
	@echo "✓ Repair verification complete"

## resilience: Verify Byzantine fault tolerance
resilience: $(RESILIENCE_OUT)
	@echo "Running TLC model checker on resilience..."
	@mkdir -p $(RESILIENCE_OUT)
	@cd $(RESILIENCE_DIR) && $(TLC) $(TLC_FLAGS) -config resilience.cfg resilience.tla -metadir ../../$(RESILIENCE_OUT)
	@echo "✓ Resilience verification complete"

## sampling: Verify PS-P sampling algorithm
sampling: $(SAMPLING_OUT)
	@echo "Running TLC model checker on PS-P sampling..."
	@mkdir -p $(SAMPLING_OUT)
	@cd $(SAMPLING_DIR) && $(TLC) $(TLC_FLAGS) -config ps_p_sampling.cfg ps_p_sampling.tla -metadir ../../$(SAMPLING_OUT)
	@echo "✓ PS-P sampling verification complete"

## partition: Verify network partition recovery
partition: $(PARTITION_OUT)
	@echo "Running TLC model checker on partition recovery..."
	@mkdir -p $(PARTITION_OUT)
	@cd $(PARTITION_DIR) && $(TLC) $(TLC_FLAGS) partition_recovery.tla -metadir ../../$(PARTITION_OUT)
	@echo "✓ Partition recovery verification complete"

## gst: Verify GST model
gst: $(GST_OUT)
	@echo "Running TLC model checker on GST model..."
	@mkdir -p $(GST_OUT)
	@cd $(GST_DIR) && $(TLC) $(TLC_FLAGS) full_gst_model.tla -metadir ../../$(GST_OUT)
	@echo "✓ GST model verification complete"

## integration: Verify event flow integration
integration: $(INTEGRATION_OUT)
	@echo "Running TLC model checker on event flow integration..."
	@mkdir -p $(INTEGRATION_OUT)
	@cd $(INTEGRATION_DIR) && $(TLC) $(TLC_FLAGS) event_flow.tla -metadir ../../$(INTEGRATION_OUT)
	@echo "✓ Event flow integration verification complete"

## integration-test: Run integration test configuration
integration-test: $(INTEGRATION_OUT)
	@echo "Running TLC model checker on integration test configuration..."
	@mkdir -p $(INTEGRATION_OUT)
	@cd $(INTEGRATION_DIR) && $(TLC) $(TLC_FLAGS) -config master_test.cfg event_flow.tla -metadir ../../$(INTEGRATION_OUT)
	@echo "✓ Integration test verification complete"

## dynamic-timeouts: Verify dynamic timeouts
dynamic-timeouts: $(TIMEOUTS_OUT)
	@echo "Running TLC model checker on dynamic timeouts..."
	@mkdir -p $(TIMEOUTS_OUT)
	@cd $(TIMEOUTS_DIR) && $(TLC) $(TLC_FLAGS) dynamic_timeouts.tla -metadir ../../$(TIMEOUTS_OUT)
	@echo "✓ Dynamic timeouts verification complete"

## master: Verify full Alpenglow protocol
master: $(MASTER_OUT)
	@echo "Running TLC model checker on complete Alpenglow protocol..."
	@mkdir -p $(MASTER_OUT)
	@cd $(SPEC_DIR) && $(TLC) $(TLC_FLAGS) alpenglow_master.tla -metadir ../../$(MASTER_OUT)
	@echo "✓ Complete Alpenglow protocol verification complete"

## master-test: Run master test configuration
master-test: $(MASTER_OUT)
	@echo "Running TLC model checker on master test configuration..."
	@mkdir -p $(MASTER_OUT)
	@cd $(SPEC_DIR) && $(TLC) $(TLC_FLAGS) -config $(MASTER_TEST_CFG) alpenglow_master.tla -metadir ../../$(MASTER_OUT)
	@echo "✓ Master test verification complete"

## liveness: Alias for progress (will expand as we add more liveness properties)
liveness: progress fastpath bounded liveness-lemmas dynamic-timeouts

## certificates-deadlock: Check certificates for deadlocks
certificates-deadlock: $(CERT_OUT)
	@echo "Checking certificates for deadlocks..."
	@mkdir -p $(CERT_OUT)
	@cd $(CERT_DIR) && $(TLC) $(TLC_FLAGS) $(TLC_DEADLOCK) -config cert.cfg cert.tla -metadir ../../$(CERT_OUT)

## rotor-deadlock: Check rotor for deadlocks
rotor-deadlock: $(ROTOR_OUT)
	@echo "Checking rotor for deadlocks..."
	@mkdir -p $(ROTOR_OUT)
	@cd $(ROTOR_DIR) && $(TLC) $(TLC_FLAGS) $(TLC_DEADLOCK) -config rotor.cfg rotor.tla -metadir ../../$(ROTOR_OUT)

## votor-deadlock: Check votor for deadlocks
votor-deadlock: $(VOTOR_OUT)
	@echo "Checking votor for deadlocks..."
	@mkdir -p $(VOTOR_OUT)
	@cd $(VOTOR_DIR) && $(TLC) $(TLC_FLAGS) $(TLC_DEADLOCK) -config votor.cfg votor.tla -metadir ../../$(VOTOR_OUT)

## timeout-deadlock: Check timeout for deadlocks
timeout-deadlock: $(TIMEOUT_OUT)
	@echo "Checking timeout for deadlocks..."
	@mkdir -p $(TIMEOUT_OUT)
	@cd $(TIMEOUT_DIR) && $(TLC) $(TLC_FLAGS) $(TLC_DEADLOCK) -config timeout_skip.cfg timeout_skip.tla -metadir ../../$(TIMEOUT_OUT)

## leader-deadlock: Check leader rotation for deadlocks
leader-deadlock: $(LEADER_OUT)
	@echo "Checking leader rotation for deadlocks..."
	@mkdir -p $(LEADER_OUT)
	@cd $(LEADER_DIR) && $(TLC) $(TLC_FLAGS) $(TLC_DEADLOCK) -config leader_rotation.cfg leader_rotation.tla -metadir ../../$(LEADER_OUT)

## safety-deadlock: Check safety properties for deadlocks
safety-deadlock: $(SAFETY_OUT)
	@echo "Checking safety properties for deadlocks..."
	@mkdir -p $(SAFETY_OUT)
	@cd $(SAFETY_DIR) && $(TLC) $(TLC_FLAGS) $(TLC_DEADLOCK) -config safety.cfg safety.tla -metadir ../../$(SAFETY_OUT)

## progress-deadlock: Check progress properties for deadlocks
progress-deadlock: $(LIVENESS_OUT)
	@echo "Checking progress properties for deadlocks..."
	@mkdir -p $(LIVENESS_OUT)
	@cd $(LIVENESS_DIR) && $(TLC) $(TLC_FLAGS) $(TLC_DEADLOCK) -config progress_partial_sync.cfg progress_partial_sync.tla -metadir ../../$(LIVENESS_OUT)

fastpath-deadlock: $(LIVENESS_OUT)
	@echo "Checking fast path completion for deadlocks..."
	@mkdir -p $(LIVENESS_OUT)
	@cd $(LIVENESS_DIR) && $(TLC) $(TLC_FLAGS) $(TLC_DEADLOCK) -config fast_path_completion.cfg fast_path_completion.tla -metadir ../../$(LIVENESS_OUT)

bounded-deadlock: $(LIVENESS_OUT)
	@echo "Checking bounded finalization for deadlocks..."
	@mkdir -p $(LIVENESS_OUT)
	@cd $(LIVENESS_DIR) && $(TLC) $(TLC_FLAGS) $(TLC_DEADLOCK) -config bounded_finalization.cfg bounded_finalization.tla -metadir ../../$(LIVENESS_OUT)

## quick-check: Fast syntax and basic checks
quick-check: syntax-check
	@echo "✓ Quick syntax check complete"

## progress-trace: Generate execution trace for progress properties
progress-trace: $(LIVENESS_OUT)
	@echo "Generating execution trace for progress properties..."
	@mkdir -p $(LIVENESS_OUT)
	@cd $(LIVENESS_DIR) && $(TLC) -simulate -depth 15 -config progress_partial_sync.cfg progress_partial_sync.tla -metadir ../../$(LIVENESS_OUT)

## clean: Remove all build artifacts
clean:
	@echo "Cleaning build artifacts..."
	@rm -rf $(BUILD_DIR)
	@find $(SPEC_DIR) -name "*.out" -delete 2>/dev/null || true
	@find $(SPEC_DIR) -name "MC.tla" -delete 2>/dev/null || true
	@find $(SPEC_DIR) -name "MC.cfg" -delete 2>/dev/null || true
	@find $(SPEC_DIR) -name "states" -type d -exec rm -rf {} + 2>/dev/null || true
	@echo "✓ Clean complete"

## info: Show project information
info:
	@echo "Alpenglow Formal Verification Project"
	@echo "===================================="
	@echo "Safety Protocols:"
	@echo "  - Certificates:    $(CERT_TLA)"
	@echo "  - Rotor:          $(ROTOR_TLA)"
	@echo "  - Votor:          $(VOTOR_TLA)"
	@echo "  - Timeout:        $(TIMEOUT_TLA)"
	@echo "  - Leader Rotation: $(LEADER_TLA)"
	@echo "  - Safety:         $(SAFETY_TLA)"
	@echo "  - Pool:           $(POOL_TLA)"
	@echo "  - Blokstor:       $(BLOKSTOR_TLA)"
	@echo "  - Repair:         $(REPAIR_TLA)"
	@echo "  - Resilience:     $(RESILIENCE_TLA)"
	@echo ""
	@echo "Liveness Protocols:"
	@echo "  - Progress:       $(PROGRESS_TLA)"
	@echo "  - Fast Path:      $(FASTPATH_TLA)"
	@echo "  - Bounded:        $(BOUNDED_TLA)"
	@echo "  - Dynamic Timeouts: $(DYNAMIC_TIMEOUTS_TLA)"
	@echo ""
	@echo "Special Modules:"
	@echo "  - PS-P Sampling:  $(PS_P_TLA)"
	@echo "  - GST Model:      $(GST_TLA)"
	@echo "  - Partition:      $(PARTITION_TLA)"
	@echo "  - Integration:    $(EVENT_FLOW_TLA)"
	@echo "  - Master:         $(ALPENGLOW_MASTER_TLA)"
	@echo ""

# Create output directories
$(CERT_OUT):
	@mkdir -p $(CERT_OUT)

$(ROTOR_OUT):
	@mkdir -p $(ROTOR_OUT)

$(VOTOR_OUT):
	@mkdir -p $(VOTOR_OUT)

$(TIMEOUT_OUT):
	@mkdir -p $(TIMEOUT_OUT)

$(LEADER_OUT):
	@mkdir -p $(LEADER_OUT)

$(SAFETY_OUT):
	@mkdir -p $(SAFETY_OUT)

$(LIVENESS_OUT):
	@mkdir -p $(LIVENESS_OUT)

$(POOL_OUT):
	@mkdir -p $(POOL_OUT)

$(BLOKSTOR_OUT):
	@mkdir -p $(BLOKSTOR_OUT)

$(REPAIR_OUT):
	@mkdir -p $(REPAIR_OUT)

$(RESILIENCE_OUT):
	@mkdir -p $(RESILIENCE_OUT)

$(SAMPLING_OUT):
	@mkdir -p $(SAMPLING_OUT)

$(PARTITION_OUT):
	@mkdir -p $(PARTITION_OUT)

$(GST_OUT):
	@mkdir -p $(GST_OUT)

$(INTEGRATION_OUT):
	@mkdir -p $(INTEGRATION_OUT)

$(TIMEOUTS_OUT):
	@mkdir -p $(TIMEOUTS_OUT)

$(MASTER_OUT):
	@mkdir -p $(MASTER_OUT)

# File dependencies
$(CERT_OUT)/cert.out: $(CERT_TLA) $(CERT_CFG) | $(CERT_OUT)
$(ROTOR_OUT)/rotor.out: $(ROTOR_TLA) $(ROTOR_CFG) | $(ROTOR_OUT)
$(VOTOR_OUT)/votor.out: $(VOTOR_TLA) $(VOTOR_CFG) | $(VOTOR_OUT)
$(TIMEOUT_OUT)/timeout_skip.out: $(TIMEOUT_TLA) $(TIMEOUT_CFG) | $(TIMEOUT_OUT)
$(LEADER_OUT)/leader_rotation.out: $(LEADER_TLA) $(LEADER_CFG) | $(LEADER_OUT)
$(SAFETY_OUT)/safety.out: $(SAFETY_TLA) $(SAFETY_CFG) | $(SAFETY_OUT)
$(LIVENESS_OUT)/progress_partial_sync.out: $(PROGRESS_TLA) $(PROGRESS_CFG) | $(LIVENESS_OUT)
$(POOL_OUT)/pool.out: $(POOL_TLA) $(POOL_CFG) | $(POOL_OUT)
$(BLOKSTOR_OUT)/blokstor.out: $(BLOKSTOR_TLA) $(BLOKSTOR_CFG) | $(BLOKSTOR_OUT)
$(REPAIR_OUT)/repair.out: $(REPAIR_TLA) $(REPAIR_CFG) | $(REPAIR_OUT)
$(RESILIENCE_OUT)/resilience.out: $(RESILIENCE_TLA) $(RESILIENCE_CFG) | $(RESILIENCE_OUT)
$(SAMPLING_OUT)/ps_p_sampling.out: $(PS_P_TLA) $(PS_P_CFG) | $(SAMPLING_OUT)